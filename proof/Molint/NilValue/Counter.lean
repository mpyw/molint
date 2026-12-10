import Molint.NilValue.Silent

/-!
# Counterexamples: the guards of the rule, and the rules it replaced

A theorem about what the rule reports is worth only as much as its
hypotheses, and a hypothesis that nothing contradicts may be one too many.
Each hypothesis of `Prog.reports_sound` that costs something has a program
here that passes every other check and breaks it, and each rule that
`design/rules.md` rejects has a program that it gets wrong.

| Rejected rule, or gap                                          | Theorem                  |
| -------------------------------------------------------------- | ------------------------ |
| φ-nodes not followed                                           | `nophi_incomplete`       |
| φ-nodes followed to a fixed depth (a nil that needs two rounds) | `shallow_incomplete`     |
| the checks on the way ignored                                  | `nocheck_unsound`        |
| `v == nil` on `&T{}` counted (a dead check)                    | `dead_check_unsound`     |
| `v == nil` on a φ-node that is never nil, counted              | `dead_check_phi_unsound` |
| branches that correlate (an accepted gap)                      | `correlated_unsound`     |

These theorems replace the former specs `nil_value_nophi`,
`nil_value_nocheck`, `nil_value_dead_check` and `nil_value_correlated`,
written in FSL and removed from the repository.

The programs are Go with nil for the bad constant, the nil value rule's own.
In the model nil is `.bad`, `&T{}` is `.built`, `v == nil` is `.isBad`, and
`v != nil` is `.notBad`.
-/

namespace Molint.NilValue

/-! ## φ-nodes are followed -/

/-- The rule that does not follow φ-nodes: a nil is the constant, or
anything under a check that `v == nil` held. -/
def Prog.noPhiReports (prog : Prog) : Bool :=
  match prog.retCheck with
  | .isBad => true
  | .notBad => false
  | .absent => prog.retV == .bad

/-- ```go
var p *T
if c { p = x }
return p
```
Blocks: 0 entry, 1 the `if` body, 2 the join. -/
def ifNil : Prog where
  preds := [[], [0], [0, 1]]
  phis := [⟨2, [⟨.bad, .absent⟩, ⟨.out, .absent⟩]⟩]
  ret := 2
  retV := .phi 0
  retCheck := .absent

/-- **A rule that does not follow φ-nodes misses `var p *T; if c { p = x };
return p`.** The run that skips the `if` returns the nil constant. -/
theorem nophi_incomplete :
    ifNil.wf = true ∧ ifNil.reports = true ∧ ifNil.noPhiReports = false ∧
      ∃ path, ifNil.Returns path :=
  ⟨by decide, by decide, by decide, ifNil.reports_sound (by decide) (by decide)⟩

/-- ```go
a, b := &T{}, &T{}
for cond() { a, b = b, nil }
return a
```
Blocks: 0 entry, 1 the loop header, 2 the body, 3 the exit. `a` is the φ-node
0 and `b` the φ-node 1, both in the header. The nil that the body gives `b`
reaches `a` one round later. -/
def swapLoop : Prog where
  preds := [[], [0, 2], [1], [1]]
  phis := [⟨1, [⟨.built, .absent⟩, ⟨.phi 1, .absent⟩]⟩,
           ⟨1, [⟨.built, .absent⟩, ⟨.bad, .absent⟩]⟩]
  ret := 3
  retV := .phi 0
  retCheck := .absent

/-- **A rule that follows φ-nodes to a fixed depth misses a nil that needs
two rounds.** The depth of the rule here is cut to 2, and `a, b = b, nil`
brings the nil to `a` in two φ-nodes. The rule follows them to any depth,
and soundness gives the run. -/
theorem shallow_incomplete :
    swapLoop.wf = true ∧ swapLoop.reports = true ∧
      swapLoop.isBadGo 2 [] swapLoop.retV swapLoop.retCheck = false ∧
      ∃ path, swapLoop.Returns path :=
  ⟨by decide, by decide, by decide, swapLoop.reports_sound (by decide) (by decide)⟩

/-! ## Checks are read at their own edge -/

/-- The program with every check taken off. -/
def Prog.stripChecks (prog : Prog) : Prog :=
  { prog with
    phis := prog.phis.map fun ph =>
      { ph with ops := ph.ops.map fun op => { op with check := .absent } }
    retCheck := .absent }

/-- The rule that ignores the nil checks on the way. -/
def Prog.noCheckReports (prog : Prog) : Bool := prog.stripChecks.reports

/-- ```go
var p *T
if c { p = x }
if p == nil { p = def }
return p
```
Blocks: 0 entry, 1 `p = x`, 2 the join of `p`, whose `if p == nil` leaves by
block 3 or block 4, 3 `p = def`, 4 the join of the result. The edge from 2 to
4 is where `p != nil`. -/
def checkedP : Prog where
  preds := [[], [0], [0, 1], [2], [2, 3]]
  phis := [⟨2, [⟨.bad, .absent⟩, ⟨.out, .absent⟩]⟩,
           ⟨4, [⟨.phi 0, .notBad⟩, ⟨.built, .absent⟩]⟩]
  ret := 4
  retV := .phi 1
  retCheck := .absent

/-- **A rule that ignores the checks reports a program that no run returns
nil from.** The edge that keeps `p` runs only when `p` is not nil, and a
check that `p != nil` stops the nil that `p` may hold. The rule judges that
edge at its own check, and is silent. -/
theorem nocheck_unsound :
    checkedP.wf = true ∧ checkedP.reports = false ∧ checkedP.noCheckReports = true ∧
      ¬ ∃ path, checkedP.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨path, h⟩
  have := Prog.reports_complete h
  have h0 : checkedP.reports = false := by decide
  simp_all

/-! ## A check that can never pass -/

/-- `p := &T{}; if p == nil { return p }`. The branch is dead. -/
def deadCheck : Prog where
  preds := [[]]
  phis := []
  ret := 0
  retV := .built
  retCheck := .isBad

/-- **Without the dead-check clause of `Prog.wf`, the rule is unsound.** The
rule takes `v == nil` as making `v` nil, whether the branch can be taken or
not (the accepted gap of design/rules.md). The check on `&T{}` stops every
run. -/
theorem dead_check_unsound :
    deadCheck.wf = false ∧ deadCheck.reports = true ∧ ¬ ∃ path, deadCheck.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨path, -, -, w, hw, -⟩
  simp [Prog.useValue, deadCheck, evalV, Check.apply] at hw

/-- The same, where the value is a φ-node that no run makes nil: the dead
check of the nil value rule is about the runs, not only about `&T{}`.
```go
p := &T{}
if c { p = &T{} }
if p == nil { return p }
```
-/
def deadCheckPhi : Prog where
  preds := [[], [0], [0, 1]]
  phis := [⟨2, [⟨.built, .absent⟩, ⟨.built, .absent⟩]⟩]
  ret := 2
  retV := .phi 0
  retCheck := .isBad

/-- Every value of the φ-node is non-nil. -/
theorem deadCheckPhi_value : ∀ path w, evalV deadCheckPhi path (.phi 0) = some w → w = .good
  | [], w, h => by simp [evalV] at h
  | v :: rest, w, h => by
    by_cases hb : v.blk = 2
    · rcases v with ⟨b, k⟩
      have hb' : b = 2 := hb
      subst hb'
      rcases k with _ | _ | k
      · simp [evalV, deadCheckPhi, Check.apply] at h
        exact h.symm
      · simp [evalV, deadCheckPhi, Check.apply] at h
        exact h.symm
      · simp [evalV, deadCheckPhi] at h
    · simp [evalV, deadCheckPhi, hb] at h
      exact deadCheckPhi_value rest w h

/-- **A check on a φ-node that no run makes nil is dead too**, and the rule
reports it. The clause of `Prog.wf` is about the runs, not only about
`&T{}`. -/
theorem dead_check_phi_unsound :
    deadCheckPhi.wf = false ∧ deadCheckPhi.reports = true ∧
      ¬ ∃ path, deadCheckPhi.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨path, -, -, w, hw, -⟩
  have hw' : (evalV deadCheckPhi path (.phi 0)).bind Check.isBad.apply = some w := hw
  cases hv : evalV deadCheckPhi path (.phi 0) with
  | none => simp [hv] at hw'
  | some x =>
    have := deadCheckPhi_value path x hv
    subst this
    simp [hv, Check.apply] at hw'

/-! ## A value from outside that no check tests -/

/-- `p := f(); if p == nil { return p }`. -/
def checkedOutside : Prog where
  preds := [[]]
  phis := []
  ret := 0
  retV := .out
  retCheck := .isBad

/-- A value from outside is reported when a check says it is nil, and the
run that passes the check exists. -/
theorem checked_outside_reported :
    checkedOutside.wf = true ∧ checkedOutside.reports = true ∧
      ∃ path, checkedOutside.Returns path :=
  ⟨by decide, by decide, checkedOutside.reports_sound (by decide) (by decide)⟩

/-! ## Branches that correlate -/

/-- A branch condition of an edge: the block entered, the index of its edge,
and which condition it tests, with its sense. -/
abbrev Labels := Nat → Nat → Option (Nat × Bool)

/-- A run takes every test of one condition the same way. This is what the
model leaves out: it lets a run take two tests of one condition in opposite
senses, as design/rules.md says (a nil value is nil on some path, with
branches taken as independent). -/
def Consistent (lab : Labels) (path : List Visit) : Prop :=
  ∀ v ∈ path, ∀ w ∈ path, ∀ c s s', lab v.blk v.k = some (c, s) → lab w.blk w.k = some (c, s') → s = s'

/-- ```go
p := nil
if c { p = &T{} }
if c { return p }
return &T{}
```
Blocks: 0 entry, 1 `p = &T{}`, 2 the join of `p` and the second `if c`,
3 `return p`, 4 `return &T{}`. -/
def correlated : Prog where
  preds := [[], [0], [0, 1], [2], [2]]
  phis := [⟨2, [⟨.bad, .absent⟩, ⟨.built, .absent⟩]⟩]
  ret := 3
  retV := .phi 0
  retCheck := .absent

/-- The edges that test `c`: block 1 and block 3 are entered when it is
true, block 2's first edge and block 4 when it is false. -/
def correlatedLabels : Labels
  | 1, 0 => some (0, true)
  | 2, 0 => some (0, false)
  | 3, 0 => some (0, true)
  | 4, 0 => some (0, false)
  | _, _ => none

/-- **The rule reads branches as independent, and reports a nil that no run
returns when two branches test one condition.** `c` is false at the first
`if` for the nil edge, and true at the second for the return. The model's
runs take that path, which soundness covers. A run that takes `c` the same way
twice cannot. design/rules.md lists this under its gaps. -/
theorem correlated_unsound :
    correlated.wf = true ∧ correlated.reports = true ∧ (∃ path, correlated.Returns path) ∧
      ¬ ∃ path, correlated.Returns path ∧ Consistent correlatedLabels path := by
  refine ⟨by decide, by decide, correlated.reports_sound (by decide) (by decide), ?_⟩
  rintro ⟨path, ⟨hv, hh, w, hw, hrep⟩, hcons⟩
  cases path with
  | nil => simp [here, correlated] at hh
  | cons v rest =>
    cases hv with
    | cons hv' he =>
      have hb : v.blk = 3 := hh
      rcases v with ⟨b, k⟩
      have hb' : b = 3 := hb
      subst hb'
      rcases k with _ | k
      · simp [correlated, Prog.predsOf] at he
        cases rest with
        | nil => simp [here] at he
        | cons v' rest' =>
          cases hv' with
          | cons hv'' he' =>
            simp only [here] at he
            rcases v' with ⟨b', k'⟩
            have he2 : b' = 2 := by simpa using he.symm
            subst he2
            rcases k' with _ | _ | k'
            · have := hcons ⟨3, 0⟩ (by simp) ⟨2, 0⟩ (by simp) 0 true false (by simp [correlatedLabels])
                (by simp [correlatedLabels])
              simp at this
            · simp [Prog.useValue, evalV, correlated, Check.apply, PV.reportable] at hw hrep
              subst hw
              simp at hrep
            · simp [correlated, Prog.predsOf] at he'
      · simp [correlated, Prog.predsOf] at he

end Molint.NilValue
