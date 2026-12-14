import Molint.Memory.Search

/-!
# Counterexamples that need a loop

`Counter.lean` proves a program has no run by searching every run of a
graph with no cycle. The two guards of `pairStep` and `pairStores` that
this file covers are needed only where a load can be read in an earlier
iteration than the one that returns, so their programs have a loop.

| Guard                                                          | Theorem                    |
| -------------------------------------------------------------- | -------------------------- |
| one load comes first on every path: it is not walked as the later one (`pairLoadBefore`) | `loop_loads_unsound` |
| a load is read along an edge only where the φ-node's block dominates it (`pairStep`)     | `loop_load_incomplete` |

The first needs no run, which a loop does not let a search show: the proof
follows the shape of a run instead. A run that returns ends in the return's
block, entered from the body, and the body was entered from the entry or
from itself. Each case reads the values off the trace.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The rule that walks two loads in both orders, though one comes first on
every path to the other: `pairStores` with the guards of `pairLoadBefore`
removed. It judges a pair of stores of constants, as `Counter.lean`'s
rejected rules do. -/
def Prog.anyOrderReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .load b i, .load b' j =>
    let judge : List Key → Bool → Pos → Pos → Bool × List Key := fun ks _ pd gd =>
      (match prog.storedU pd, prog.storedS gd with
        | some (.nilC, _), some .bad => true
        | _, _ => false, ks)
    (prog.storesFrom .u .s ⟨b, i⟩ ⟨b', j⟩ judge []).1 ||
      (prog.storesFrom .s .u ⟨b', j⟩ ⟨b, i⟩ (fun ks o gd pd => judge ks o pd gd) []).1
  | _, _ => false

/-- The rule that reads a load along each edge of a φ-node, though the
φ-node's block does not dominate the load: `pairStep` without the test. The
nil edge is paired with the stores that reach the load along that edge. -/
def Prog.edgewiseReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .phi z, .load b i =>
    (List.range (prog.edges z).length).any fun k =>
      ((prog.edges z)[k]?.map (·.uop) == some .nilC) &&
        (prog.storesOnEdge .s ⟨b, i⟩ z k).any fun d => prog.storedS d == some .bad
  | _, _ => false

/-- A loop whose body loads `u` and `s`, stores `nil` and good, and returns them in the same iteration:
`u = &T{}; s = true; for { a := u; b := s; u = nil; s = false; if cond() { return a, b } }`.
The first iteration reads `(&T{}, true)`, every later one `(nil, false)`. -/
def loopLoadsProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false), (.storeU .lit .absent), (.storeS .bad)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩, ⟨1, .nilC, .absent, .bad⟩],
      [.loadU, .loadS, (.storeU .nilC .absent), (.storeS .good)]⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩], []⟩]
  ret := 2
  retP := (.load 1 0)
  retCheck := .absent
  retS := (.load 1 1)
  fu := true
  fs := true

/-- A loop whose body loads `s`, then branches: the nil pointer with a good `s`, or an `&T{}` with a bad `s`,
and returns the pointer with the load:
`for { e := s; var x *T; if cond() { x = nil; s = false } else { x = &T{}; s = true }; if cond() { return x, e } }`.
The load reads what the previous iteration left, so `(nil, true)` is returned after an iteration of each branch. -/
def loopLoadProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [(.allocS false)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [.loadS]⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩], [(.storeS .good)]⟩,
    ⟨true, false, [⟨2, .nilC, .absent, .bad⟩, ⟨4, .lit, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩,
    ⟨false, false, [⟨3, .nilC, .absent, .bad⟩], []⟩]
  ret := 5
  retP := (.phi 3)
  retCheck := .absent
  retS := (.load 1 0)
  fu := false
  fs := true

/-- **A φ-node's block need not dominate the load it reads.** `LoopLoad` has
a run: the else branch leaves `s` bad, and the next iteration takes the then
branch, with the nil pointer and the load of the bad `s`. The rule reports
it, since the load is judged whole. The rule that reads the load along each
edge pairs the nil edge with the good store of its own branch, and misses it. -/
theorem loop_load_incomplete :
    loopLoadProg.wf = true ∧ loopLoadProg.reports = true ∧
      loopLoadProg.edgewiseReports = false ∧ ∃ path, loopLoadProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.search_sound (d := 7) .nil (by decide)

/-- A visit that follows nothing but the entry has no edge to take: a run
whose last visit is of block 0 is empty. -/
theorem loopLoads_here_zero {rest : List Visit} (hv : Valid loopLoadsProg rest)
    (h : here rest = 0) : rest = [] := by
  rcases rest with _ | ⟨⟨b, k⟩, r⟩
  · rfl
  · cases hv with
    | cons _ he =>
      obtain ⟨e, he, _⟩ := he
      have hb : b = 0 := h
      subst hb
      simp [Prog.edges, loopLoadsProg] at he

/-- The visits of `LoopLoads`: the body is entered from the entry or from the
body, and the return from the body. -/
theorem loopLoads_valid_cons {w : Visit} {rest : List Visit}
    (hv : Valid loopLoadsProg (w :: rest)) :
    (w.blk = 1 ∧ w.k = 0 ∧ rest = []) ∨
    (w.blk = 1 ∧ w.k = 1 ∧ ∃ u r, rest = u :: r ∧ u.blk = 1) ∨
    (w.blk = 2 ∧ w.k = 0 ∧ ∃ u r, rest = u :: r ∧ u.blk = 1) := by
  rcases w with ⟨b, k⟩
  cases hv with
  | cons hrest he =>
    obtain ⟨e, he, hp⟩ := he
    simp only at he hp
    rcases b with _ | _ | _ | b
    · simp [Prog.edges, loopLoadsProg] at he
    · rcases k with _ | _ | k
      · left
        simp [Prog.edges, loopLoadsProg] at he
        subst he
        exact ⟨rfl, rfl, loopLoads_here_zero hrest hp.symm⟩
      · right; left
        simp [Prog.edges, loopLoadsProg] at he
        subst he
        rcases rest with _ | ⟨u, r⟩
        · simp [here] at hp
        · exact ⟨rfl, rfl, u, r, rfl, by simpa [here] using hp.symm⟩
      · simp [Prog.edges, loopLoadsProg] at he
    · rcases k with _ | k
      · right; right
        simp [Prog.edges, loopLoadsProg] at he
        subst he
        rcases rest with _ | ⟨u, r⟩
        · simp [here] at hp
        · exact ⟨rfl, rfl, u, r, rfl, by simpa [here] using hp.symm⟩
      · simp [Prog.edges, loopLoadsProg] at he
    · simp [Prog.edges, loopLoadsProg] at he

/-- **`LoopLoads` has no run that returns the pair.** The first iteration
reads `(&T{}, true)` and every later one `(nil, false)`. -/
theorem loopLoads_no_run : ¬ ∃ path, loopLoadsProg.Returns path := by
  rintro ⟨path, hv, hh, ⟨v, hv1, hrep⟩, hS⟩
  rcases path with _ | ⟨⟨b, k⟩, p1⟩
  · exact absurd hh (by decide)
  · rcases loopLoads_valid_cons hv with ⟨hb, _⟩ | ⟨hb, _⟩ | ⟨hb, hk, u, r, rfl, hu⟩
    · simp only at hb
      subst hb
      exact absurd (show (1 : Nat) = 2 from hh) (by decide)
    · simp only at hb
      subst hb
      exact absurd (show (1 : Nat) = 2 from hh) (by decide)
    · simp only at hb hk
      subst hb hk
      cases hv with
      | cons hv' _ =>
        rcases loopLoads_valid_cons hv' with ⟨_, hk1, hr⟩ | ⟨_, hk1, w, r2, hr, hw⟩ | ⟨hb1, _⟩
        · rcases u with ⟨ub, uk⟩
          simp only at hu hk1
          subst hu hk1 hr
          have : loopLoadsProg.evalAlt (loopLoadsProg.trace [⟨2, 0⟩, ⟨1, 0⟩]) loopLoadsProg.retP
              loopLoadsProg.retCheck false = some .nonNil := by decide
          rw [this] at hv1
          cases hv1
          exact absurd hrep (by decide)
        · rcases u with ⟨ub, uk⟩
          rcases w with ⟨wb, wk⟩
          simp only at hu hk1 hw
          subst hu hk1 hr hw
          have : loopLoadsProg.evalS (loopLoadsProg.trace
              (⟨2, 0⟩ :: ⟨1, 1⟩ :: ⟨1, wk⟩ :: r2)) loopLoadsProg.retS = some .good := rfl
          rw [this] at hS
          cases hS
        · exact absurd (hb1.symm.trans hu) (by decide)

/-- **The load that comes first is not walked as the later one.** In
`LoopLoads` the load of `u` comes first on every path to the load of `s`.
The rule walks only back from the load of `s`, and is silent. A rule that
walks both orders also walks back from the load of `u`, past the load of `s`
of the iteration before, and pairs the nil of one iteration with the bad `s`
of another. No run returns the pair. -/
theorem loop_loads_unsound :
    loopLoadsProg.wf = true ∧ loopLoadsProg.anyOrderReports = true ∧
      loopLoadsProg.reports = false ∧ ¬ ∃ path, loopLoadsProg.Returns path :=
  ⟨by decide, by decide, by decide, loopLoads_no_run⟩

end Molint.Memory
