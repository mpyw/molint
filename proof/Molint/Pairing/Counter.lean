import Molint.Pairing.Silent

/-!
# Counterexamples: the guards of the rule, and the rules it replaced

A theorem about what the rule reports is worth only as much as its
hypotheses, and a hypothesis that nothing contradicts may be one too many.
Each hypothesis of `Prog.reports_sound` that costs something has a program
here that passes every other check and breaks it. Each rule that
`design/rules.md` rejects has a program that it reports and that no run
returns.

| Rejected rule, or gap                                  | Theorem                |
| ------------------------------------------------------ | ---------------------- |
| pointer and second result judged apart                 | `naive_unsound`        |
| an earlier block judged whole                          | `nonrecursive_unsound` |
| `u == nil` on `&T{}` counted (a dead check)            | `dead_check_unsound`   |
| the block of `g`'s φ taken first (issue #65)           | `firstBlock_unsound`   |
| (the coherence clause of `Prog.wf`)                    | `incoherent_incomplete` |

These theorems replace the former specs `pairing_naive`, `pairing_nonrecursive`
and `nil_value_dead_check`, written in FSL and removed from the repository.
-/

namespace Molint.Pairing

/-! ## The rejected rules -/

/-- Some chain of φ-operands, at most `fuel` long, brings the nil constant. -/
def PRef.nilFrom (prog : Prog) : Nat → PRef → Bool
  | 0, _ => false
  | _ + 1, .nilC => true
  | f + 1, .phi z => (prog.edges z).any fun e => e.uop.nilFrom prog f
  | _ + 1, _ => false

/-- Some chain of φ-operands, at most `fuel` long, brings the bad constant. -/
def SRef.badFrom (prog : Prog) : Nat → SRef → Bool
  | 0, _ => false
  | _ + 1, .bad => true
  | f + 1, .phi z => (prog.edges z).any fun e => e.sop.badFrom prog f
  | _ + 1, _ => false

/-- The rule that judges the pointer and the second result apart: a report
when the pointer may be nil and the second result may be bad, along
any edges at all. -/
def Prog.naiveReports (prog : Prog) : Bool :=
  prog.retP.nilFrom prog (prog.n + 1) && prog.retS.badFrom prog (prog.n + 1)

/-- The rule that pairs the two along the edges of the return's φ-node
block, and judges what an edge brings whole. -/
def Prog.nonrecReports (prog : Prog) : Bool :=
  if prog.retP == .phi prog.ret && prog.retS == .phi prog.ret then
    (prog.edges prog.ret).any fun e =>
      e.uop.nilFrom prog (prog.n + 1) && e.sop.badFrom prog (prog.n + 1)
  else prog.naiveReports

/-- A run that returns stands in `ret`, entered by one of its edges. -/
theorem Prog.Returns.last {prog : Prog} {path : List Visit} (h : prog.Returns path)
    (hr : prog.ret ≠ 0) :
    ∃ k rest e, path = ⟨prog.ret, k⟩ :: rest ∧ (prog.edges prog.ret)[k]? = some e ∧
      Valid prog rest ∧ e.pred = here rest := by
  obtain ⟨hv, hh, -⟩ := h
  cases path with
  | nil => exact absurd hh.symm hr
  | cons v rest =>
    cases hv with
    | cons hv' he =>
      obtain ⟨e, he, hp⟩ := he
      have : v.blk = prog.ret := hh
      refine ⟨v.k, rest, e, ?_, ?_, hv', hp⟩
      · cases v; simp_all
      · rw [← this]; exact he

/-- `if b { u = nil; err = good } else { u = &T{}; err = Bad }; return u, err`.
Nil comes with the good value, the bad value with a non-nil pointer. -/
def naiveProg : Prog where
  blocks := [⟨false, false, []⟩,
    ⟨true, true, [⟨0, .nilC, .absent, .good⟩, ⟨0, .lit, .absent, .bad⟩]⟩]
  ret := 1
  retP := .phi 1
  retCheck := .absent
  retS := .phi 1

/-- **The rule that judges apart reports a program that returns the pair on
no run**, and the rule of this project is silent on it. -/
theorem naive_unsound :
    naiveProg.wf = true ∧ naiveProg.naiveReports = true ∧ naiveProg.reports = false ∧
      ¬ ∃ path, naiveProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨path, h⟩
  obtain ⟨k, rest, e, rfl, he, hv, hp⟩ := h.last (by decide)
  obtain ⟨-, -, ⟨v, hv1, hv2⟩, hs⟩ := h
  rcases k with _ | _ | k
  · simp [naiveProg, Prog.edges, evalS] at he hs
  · simp [naiveProg, Prog.edges] at he
    subst he
    simp [Alt.eval, evalP, naiveProg, Prog.edges, Check.apply] at hv1
    subst hv1
    simp [PV.reportable] at hv2
  · simp [naiveProg, Prog.edges] at he

/-- A loop whose header φ-nodes bring `(&T{}, Bad)` from the entry and
`(nil, f())` from the back edge, and a return that takes them:
`u, err := &T{}, nil; for next() { u, err = nil, g() }; if a { return u, err }; return &T{}, good`.
Along the header's edges, nil comes only with `f()`, the bad value only with `&T{}`. -/
def nonrecProg : Prog where
  blocks := [⟨false, false, []⟩,
    ⟨true, true, [⟨0, .lit, .absent, .bad⟩, ⟨1, .nilC, .absent, .out⟩]⟩,
    ⟨true, true, [⟨1, .phi 1, .absent, .phi 1⟩, ⟨0, .lit, .absent, .good⟩]⟩]
  ret := 2
  retP := .phi 2
  retCheck := .absent
  retS := .phi 2

/-- What every run says of the header: the two φ-nodes of the header come
from one edge. -/
theorem nonrec_header : ∀ path, Valid nonrecProg path → ∀ u s,
    evalP nonrecProg path (.phi 1) = some u → evalS nonrecProg path (.phi 1) = some s →
    (u = .nonNil ∧ s = .bad) ∨ (u = .nilC ∧ s = .unknown)
  | [], _, u, s, hu, _ => by simp [evalP] at hu
  | v :: rest, hv, u, s, hu, hs => by
    cases hv with
    | cons hv' he =>
      obtain ⟨e, he, -⟩ := he
      by_cases hb : v.blk = 1
      · rcases v with ⟨b, k⟩
        subst hb
        rcases k with _ | _ | k
        · simp [nonrecProg, Prog.edges] at he
          subst he
          simp [evalP, evalS, nonrecProg, Prog.edges, Check.apply] at hu hs
          exact .inl ⟨hu.symm, hs.symm⟩
        · simp [nonrecProg, Prog.edges] at he
          subst he
          simp [evalP, evalS, nonrecProg, Prog.edges, Check.apply] at hu hs
          exact .inr ⟨hu.symm, hs.symm⟩
        · simp [nonrecProg, Prog.edges] at he
      · simp [evalP, hb] at hu
        simp [evalS, hb] at hs
        exact nonrec_header rest hv' u s hu hs

/-- **The rule that judges the earlier block whole reports a program that
returns the pair on no run**, and the rule of this project is silent on it. -/
theorem nonrecursive_unsound :
    nonrecProg.wf = true ∧ nonrecProg.nonrecReports = true ∧ nonrecProg.naiveReports = true ∧
      nonrecProg.reports = false ∧ ¬ ∃ path, nonrecProg.Returns path := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rintro ⟨path, h⟩
  obtain ⟨k, rest, e, rfl, he, hv, hp⟩ := h.last (by decide)
  obtain ⟨-, -, ⟨v, hv1, hv2⟩, hs⟩ := h
  rcases k with _ | _ | k
  · simp [nonrecProg, Prog.edges] at he
    subst he
    simp [evalS, nonrecProg, Prog.edges] at hs
    simp [Alt.eval, evalP, nonrecProg, Prog.edges, bind_absent] at hv1
    rcases nonrec_header rest hv _ _ hv1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [PV.reportable]
  · simp [nonrecProg, Prog.edges] at he
    subst he
    simp [evalS, nonrecProg, Prog.edges] at hs
  · simp [nonrecProg, Prog.edges] at he



/-! ## The guards of `Prog.wf` -/

/-- A pointer φ-node of one block and a second-result φ-node of another.
Blocks: 0 entry, 1 loop header, 2 body, 3 exit, 4 `u = &T{}`, 5 the join.
```go
u, err := &T{}, error(nil)
for cond() { u, err = nil, &E{} }
if b { u = &T{} }
return u, err
```
-/
def mismatched : Prog where
  blocks := [⟨false, false, []⟩,
    ⟨true, true, [⟨0, .lit, .absent, .bad⟩, ⟨2, .nilC, .absent, .good⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩,
    ⟨false, false, [⟨3, .out, .absent, .out⟩]⟩,
    ⟨true, false, [⟨3, .phi 1, .absent, .out⟩, ⟨4, .lit, .absent, .out⟩]⟩]
  ret := 5
  retP := .phi 5
  retCheck := .absent
  retS := .phi 1

/-- The header's two φ-nodes come from one edge, on every run. -/
theorem mismatched_header : ∀ path, Valid mismatched path → ∀ u s,
    evalP mismatched path (.phi 1) = some u → evalS mismatched path (.phi 1) = some s →
    (u = .nonNil ∧ s = .bad) ∨ (u = .nilC ∧ s = .good)
  | [], _, u, s, hu, _ => by simp [evalP] at hu
  | v :: rest, hv, u, s, hu, hs => by
    cases hv with
    | cons hv' he =>
      obtain ⟨e, he, -⟩ := he
      by_cases hb : v.blk = 1
      · rcases v with ⟨b, k⟩
        subst hb
        rcases k with _ | _ | k
        · simp [mismatched, Prog.edges] at he
          subst he
          simp [evalP, evalS, mismatched, Prog.edges, Check.apply] at hu hs
          exact .inl ⟨hu.symm, hs.symm⟩
        · simp [mismatched, Prog.edges] at he
          subst he
          simp [evalP, evalS, mismatched, Prog.edges, Check.apply] at hu hs
          exact .inr ⟨hu.symm, hs.symm⟩
        · simp [mismatched, Prog.edges] at he
      · simp [evalP, hb] at hu
        simp [evalS, hb] at hs
        exact mismatched_header rest hv' u s hu hs

/-- `pair` before issue #65: it takes the edges of the block of `g`'s φ
first, else of `p`'s, whatever the order of the two blocks. -/
def pairGoFirstBlock (prog : Prog) : Nat → List Key → Alt → SRef → Bool × List Key
  | 0, seen, _, _ => (false, seen)
  | fuel + 1, seen, p0, g =>
    let s := p0.settle
    if s.2 then (false, seen)
    else
      let p := s.1
      match blockOf p g with
      | none => (p.isBad && g.isBad, seen)
      | some blk =>
        let key : Key := (p.ref, g, p.flag)
        if key ∈ seen then (false, seen)
        else edgeLoop (pairGoFirstBlock prog fuel) prog blk p g
          (List.range (prog.edges blk).length) (key :: seen)

def Prog.reportsFirstBlock (prog : Prog) : Bool :=
  (pairGoFirstBlock prog prog.fuel []
    { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS).1

/-- **Taking the block of `g`'s φ first is unsound.** A program whose two
results are φ-nodes of different blocks is reported, and no run returns the
pair. The former rule stepped both results along an edge of the header, the
block of `err`, and kept `u`, the φ-node of the join after the loop: it read
`u` at the visit of the join before that visit of the header, a value of
another round. -/
theorem firstBlock_unsound :
    mismatched.reportsFirstBlock = true ∧ ¬ ∃ path, mismatched.Returns path := by
  refine ⟨by decide, ?_⟩
  rintro ⟨path, h⟩
  obtain ⟨k, rest, e, rfl, he, hv, hp⟩ := h.last (by decide)
  obtain ⟨-, -, ⟨v, hv1, hv2⟩, hs⟩ := h
  rcases k with _ | _ | k
  · simp [mismatched, Prog.edges] at he
    subst he
    simp [evalS, mismatched] at hs
    simp [Alt.eval, evalP, mismatched, Prog.edges, bind_absent] at hv1
    rcases mismatched_header rest hv _ _ hv1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp_all [PV.reportable]
  · simp [mismatched, Prog.edges] at he
    subst he
    simp [Alt.eval, evalP, mismatched, Prog.edges, Check.apply] at hv1
    subst hv1
    simp [PV.reportable] at hv2
  · simp [mismatched, Prog.edges] at he

/-- **The rule takes the later block, and is silent on the same program.**
The join comes after the header, which dominates it, so the rule takes the
join's edges first and reads the header's two φ-nodes along one edge. The
program fails `Prog.wf` only for the coherence clause. -/
theorem mismatched_silent :
    mismatched.wf = false ∧ { mismatched with retS := .out }.wf = true ∧
      mismatched.reports = false ∧ ¬ ∃ path, mismatched.Returns path :=
  ⟨by decide, by decide, by decide, firstBlock_unsound.2⟩

/-- A pointer φ-node of one block and a second-result φ-node of another,
where the run reads the first at its latest visit and the second at an
earlier one. Blocks: 0 entry, 1 loop header (a φ-node of each result), 2 a
latch whose φ-node of `err` reads the header's `err`, 3 the return. The
run enters the header with `(&T{}, nil error)`, goes through the latch,
enters the header again with `(nil, good error)`, and returns `u` of the
header and `err` of the latch. -/
def incoherentMiss : Prog where
  blocks := [⟨false, false, []⟩,
    ⟨true, true, [⟨0, .lit, .absent, .bad⟩, ⟨2, .nilC, .absent, .good⟩]⟩,
    ⟨false, true, [⟨1, .out, .absent, .phi 1⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩]
  ret := 3
  retP := .phi 1
  retCheck := .absent
  retS := .phi 2

/-- **Without the coherence clause of `Prog.wf`, the rule also misses a run.**
`u` is the header's φ-node at its latest visit, which took the nil. `err` is the
latch's φ-node, which read the header's `err` at the first visit, where it
was bad. The rule pairs the header's two φ-nodes along one edge, and no edge
of the header gives both. The latch's φ-node is used at the return, which the
latch does not dominate: `PRef.placed` asks only that its block reach the
use, and go/ssa never builds such a program. -/
theorem incoherent_incomplete :
    incoherentMiss.wf = false ∧ { incoherentMiss with retP := .out }.wf = true ∧
      incoherentMiss.reports = false ∧ ∃ path, incoherentMiss.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  refine ⟨[⟨3, 0⟩, ⟨1, 1⟩, ⟨2, 0⟩, ⟨1, 0⟩], ?_, rfl, ⟨.nilC, ?_, rfl⟩, ?_⟩
  · exact .cons (.cons (.cons (.cons .nil ⟨_, rfl, rfl⟩) ⟨_, rfl, rfl⟩) ⟨_, rfl, rfl⟩)
      ⟨_, rfl, rfl⟩
  · simp [Alt.eval, evalP, incoherentMiss, Prog.edges, Check.apply]
  · simp [evalS, incoherentMiss, Prog.edges]

/-- `p := &T{}; if p == nil { return p, nil }`. The branch is dead. -/
def deadCheck : Prog where
  blocks := [⟨false, false, []⟩]
  ret := 0
  retP := .lit
  retCheck := .isNil
  retS := .bad

/-- **Without the dead-check clause of `Prog.wf`, the rule is unsound.** The
rule takes `u == nil` as making `u` nil, whether the branch can be taken
or not (`ASSUME-2` of the specs). The check on `&T{}` stops every run. -/
theorem dead_check_unsound :
    deadCheck.wf = false ∧ deadCheck.reports = true ∧ ¬ ∃ path, deadCheck.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  rintro ⟨path, -, -, ⟨v, hv, -⟩, -⟩
  simp [Alt.eval, evalP, deadCheck, Check.apply] at hv

/-! ## That the theorem is about something -/

/-- A loop that needs two rounds to return the pair.
```go
u, err := &T{}, error(good)
for cond() { if b { u = nil } else { err = nil } }
return u, err
```
Blocks: 0 entry, 1 header, 2 and 3 the arms, 4 their join, 5 the exit. -/
def twoRounds : Prog where
  blocks := [⟨false, false, []⟩,
    ⟨true, true, [⟨0, .lit, .absent, .good⟩, ⟨4, .phi 4, .absent, .phi 4⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩,
    ⟨true, true, [⟨2, .nilC, .absent, .phi 1⟩, ⟨3, .phi 1, .absent, .bad⟩]⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩]⟩]
  ret := 5
  retP := .phi 1
  retCheck := .absent
  retS := .phi 1

/-- A program with a loop, that passes `Prog.wf` and that the rule reports.
Soundness then gives its run, which goes round twice. -/
theorem two_rounds :
    twoRounds.wf = true ∧ twoRounds.reports = true ∧ ∃ path, twoRounds.Returns path :=
  ⟨by decide, by decide, twoRounds.reports_sound (by decide) (by decide)⟩

end Molint.Pairing
