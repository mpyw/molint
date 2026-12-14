import Molint.Memory.Search
import Molint.Memory.Trace

/-!
# Why `Prog.wf` asks for dominance and constant stores

The proof of soundness (INVARIANTS.md, row M5) found that the claim "the rule
reports only a return that some run makes" is **false on the first
version of `Prog.wf`**. Each program here passes every clause but the one
named, the rule reports it, and no run returns the pair. `Search.lean`'s search
shows the absence of a run for the first two, which have no cycle. The third
needs a loop, and follows the shape of a run.

| The clause that rejects it                                          | Theorem               |
| ------------------------------------------------------------------- | --------------------- |
| `placed`: a φ-node at the return whose block does not dominate it   | `phi_not_dominating_unsound` |
| `constOps`: `u == nil` on a φ-node that no edge can bring a nil through, stored | `dead_phi_check_unsound`     |
| `constOps`: two stores of φ-nodes of different blocks, in a loop (fixed, issue #65) | `storeLoop_firstBlock_unsound`, `storeLoop_silent` |
| `constOps`: two stores of φ-nodes of different blocks, in different rounds | `split_alwaysLater_incomplete`, `split_reported` |

* `placed` first asked that a φ-node's block *reaches* the use. For a pair of
  φ-nodes that is enough (`Molint.Pairing`), since the rule walks to the
  φ-node's block and a run is built from there. A load's value depends on the
  whole path, so a φ-node that is not visited on every path to the return
  makes the rule judge a store that no run takes together with the φ-node's
  edge. go/ssa never builds such a program, since a φ-node dominates its
  uses: the clause now says so.
* `deadCheck` is about a check on `&T{}` and on a load. A check
  `u == nil` on a φ-node whose operands cannot be nil is as dead, and
  `Tracer.Is` (internal/flow/tracer.go:75) counts it as a nil. It is the
  accepted gap of `dead_check_unsound`, one level in. The program that shows
  it stores the φ-node.
* `coherent` is about the φ-nodes of an edge and of the return. The two stores
  that a pair of loads is read from take the pointer and the second result of
  one run, and two φ-nodes of different blocks in them were the case of
  `Molint.Pairing.firstBlock_unsound`: the rule took the edges of the block of
  `g`'s φ-node first. It now takes the later block (issue #65), and is silent
  on `storeLoopProg` (`storeLoop_silent`). `constOps` still asks every store
  to take a constant, since a stored φ-node is read on the path to the store,
  not on the path to the load, and the proof of soundness does not follow it.
  A φ-node that a φ-node takes after a branch store has its own program
  (`phi_chain_unsound`, in `Counter.lean`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## A φ-node that does not dominate the return -/

/-- `u := &T{}`-or-nil in a function with a `defer` that loads it, and a
φ-node of the second result at the return that one path does not visit:
```go
// u in memory: Alloc nil, then
if a { u = nil; return u, s }       // block 2: no φ-node of s on this path
if b { s = true } else { s = false } // block 3, block 4, joined by a φ-node
u = &T{}; return u, s               // the φ-node's block is 3
```
Here the return is reached from block 2 (a store of nil) and from the φ-node's
block (a store of `&T{}`). No run has both the nil and the φ-node's bad edge. -/
def notDominatingProg : Prog where
  blocks :=
  [ ⟨false, false, [], [.allocU, .allocS false]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [.storeU .lit .absent]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [.storeU .nilC .absent]⟩,
    ⟨false, true, [⟨1, .nilC, .absent, .bad⟩, ⟨4, .nilC, .absent, .good⟩], []⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [.storeU .lit .absent]⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [.loadU]⟩]
  ret := 5
  retP := .load 5 0
  retCheck := .absent
  retS := .phi 3
  fu := true
  fs := false

/-- **`placed` is too weak for a load.** `notDominatingProg` passes
`Prog.wf` (the φ-node's block reaches the return), the rule reports it, and no
run returns the pair: the run through the φ-node's bad edge holds `&T{}`, and
the other run never visits the φ-node. -/
theorem phi_not_dominating_unsound :
    notDominatingProg.wfParts = [("shape", true), ("placed", false), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", true), ("phiAfterStore", true), ("constOps", true)] ∧
      notDominatingProg.reports = true ∧
      ¬ ∃ path, notDominatingProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 1, 2, 1, 3].getD b 0) (d := 3)
    (by decide) (by decide) rfl (by decide) (by decide)

/-! ## A check on a φ-node that cannot be nil -/

/-- `u = &T{}` (the store that kills the nil zero), then
`x` is `&T{}` on both arms of an `if`, and `if x == nil { u = x }`, then a
return of `u` with the nil error. The branch cannot be taken. -/
def deadPhiCheckProg : Prog where
  blocks :=
  [ ⟨false, false, [], [.allocU, .allocS true, .storeU .lit .absent]⟩,
    ⟨false, false, [⟨0, .lit, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨0, .lit, .absent, .bad⟩], []⟩,
    ⟨true, false, [⟨1, .lit, .absent, .bad⟩, ⟨2, .lit, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨3, .lit, .absent, .bad⟩], [.storeU (.phi 3) .isNil]⟩,
    ⟨false, false, [⟨3, .lit, .absent, .bad⟩, ⟨4, .lit, .absent, .bad⟩], [.loadU]⟩]
  ret := 5
  retP := .load 5 0
  retCheck := .absent
  retS := .bad
  fu := true
  fs := false

/-- **`deadCheck` is too weak for a φ-node.** The store in block 4 takes a
φ-node of two `&T{}` and sits under `x == nil`. `Tracer.Is` takes a check that
`x == nil` for the nil it names, and the rule reports. No run reaches the store,
and the other path holds `&T{}`. -/
theorem dead_phi_check_unsound :
    deadPhiCheckProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", true), ("phiAfterStore", true), ("constOps", false)] ∧
      deadPhiCheckProg.reports = true ∧
      ¬ ∃ path, deadPhiCheckProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 1, 2, 3, 4].getD b 0) (d := 4)
    (by decide) (by decide) rfl (by decide) (by decide)

/-! ## Two stores of φ-nodes of different blocks -/

/-- The loop of `Molint.Pairing`'s `mismatched`, with the pair read from two
stores in a block after it, and returned by two loads:
```go
x, e := &T{}, error(nil)
for cond() { x, e = nil, &E{} }
if b { x = &T{} }
u, s = x, e        // u and s in memory, a defer loads them
return
```
Blocks: 0 entry, 1 the loop's header (a φ-node of each), 2 its body, 3 its exit,
4 `x = &T{}`, 5 the join (a φ-node of `x`), 6 the stores and the loads. -/
def storeLoopProg : Prog where
  blocks :=
  [ ⟨false, false, [], [.allocU, .allocS false]⟩,
    ⟨true, true, [⟨0, .lit, .absent, .bad⟩, ⟨2, .nilC, .absent, .good⟩], []⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩], []⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩], []⟩,
    ⟨false, false, [⟨3, .out, .absent, .out⟩], []⟩,
    ⟨true, false, [⟨3, .phi 1, .absent, .out⟩, ⟨4, .lit, .absent, .out⟩], []⟩,
    ⟨false, false, [⟨5, .out, .absent, .out⟩],
      [.storeU (.phi 5) .absent, .storeS (.phi 1), .loadU, .loadS]⟩]
  ret := 6
  retP := .load 6 2
  retCheck := .absent
  retS := .load 6 3
  fu := true
  fs := true

theorem Prog.evalP_trace_nil_phi (prog : Prog) (z : Nat) : prog.evalP (prog.trace []) (.phi z) = none := by
  rw [Prog.trace_nil]
  have h := Prog.evalP_phi_skip prog (z := z) (prog.blockTrace 0) []
    (fun e he k => prog.blockTrace_not_enter 0 e he z k)
  rw [List.append_nil] at h
  rw [h]
  rfl

theorem Prog.evalS_trace_nil_phi (prog : Prog) (z : Nat) : prog.evalS (prog.trace []) (.phi z) = none := by
  rw [Prog.trace_nil]
  have h := Prog.evalS_phi_skip prog (z := z) (prog.blockTrace 0) []
    (fun e he k => prog.blockTrace_not_enter 0 e he z k)
  rw [List.append_nil] at h
  rw [h]
  rfl

/-- The header's two φ-nodes come from one edge, on every run. -/
theorem storeLoop_header : ∀ path, Valid storeLoopProg path → ∀ u s,
    storeLoopProg.evalP (storeLoopProg.trace path) (.phi 1) = some u →
    storeLoopProg.evalS (storeLoopProg.trace path) (.phi 1) = some s →
    (u = .nonNil ∧ s = .bad) ∨ (u = .nilC ∧ s = .good)
  | [], _, u, s, hu, _ => by
    rw [Prog.evalP_trace_nil_phi] at hu
    cases hu
  | v :: rest, hv, u, s, hu, hs => by
    cases hv with
    | cons hv' he =>
      rw [Prog.evalP_trace_phi] at hu
      rw [Prog.evalS_trace_phi] at hs
      by_cases hb : v.blk = 1
      · simp only [hb, ↓reduceIte] at hu hs
        rcases v with ⟨b, k⟩
        simp only at hb
        subst hb
        rcases k with _ | _ | k
        · simp [storeLoopProg, Prog.edges, Prog.evalP, Prog.evalS, Check.apply] at hu hs
          exact .inl ⟨hu.symm, hs.symm⟩
        · simp [storeLoopProg, Prog.edges, Prog.evalP, Prog.evalS, Check.apply] at hu hs
          exact .inr ⟨hu.symm, hs.symm⟩
        · simp [storeLoopProg, Prog.edges] at hu
      · simp only [hb, ↓reduceIte] at hu hs
        exact storeLoop_header rest hv' u s hu hs

/-- A run of `storeLoopProg` that stands in the last block entered it from the join. -/
theorem storeLoop_last {rest : List Visit} {v : Visit}
    (hv : Valid storeLoopProg (v :: rest)) (h : v.blk = 6) :
    v.k = 0 ∧ here rest = 5 := by
  cases hv with
  | cons hv' he =>
    obtain ⟨e, he, hp⟩ := he
    rcases v with ⟨b, k⟩
    simp only at h
    subst h
    rcases k with _ | k
    · simp [storeLoopProg, Prog.edges] at he
      subst he
      exact ⟨rfl, hp.symm⟩
    · simp [storeLoopProg, Prog.edges] at he

/-- The join was entered from the exit, or from `x = &T{}`. -/
theorem storeLoop_join {rest : List Visit} {w : Visit} (hv : Valid storeLoopProg (w :: rest))
    (h : w.blk = 5) :
    (w.k = 0 ∧ here rest = 3) ∨ (w.k = 1 ∧ here rest = 4) := by
  cases hv with
  | cons hv' he =>
    obtain ⟨e, he, hp⟩ := he
    rcases w with ⟨b, k⟩
    simp only at h
    subst h
    rcases k with _ | _ | k
    · simp [storeLoopProg, Prog.edges] at he
      subst he
      exact .inl ⟨rfl, hp.symm⟩
    · simp [storeLoopProg, Prog.edges] at he
      subst he
      exact .inr ⟨rfl, hp.symm⟩
    · simp [storeLoopProg, Prog.edges] at he

theorem storeLoop_retP : storeLoopProg.retP = .load 6 2 := rfl
theorem storeLoop_retS : storeLoopProg.retS = .load 6 3 := rfl
theorem storeLoop_retCheck : storeLoopProg.retCheck = .absent := rfl

/-- The pointer the return reads is the join's φ-node, read where the run stands before the
return's block. -/
theorem storeLoop_evalP (rest : List Visit) :
    storeLoopProg.evalP (storeLoopProg.trace (⟨6, 0⟩ :: rest)) (.load 6 2) =
      storeLoopProg.evalP (storeLoopProg.trace rest) (.phi 5) := by
  simp [Prog.trace_cons, Prog.blockTrace, Prog.events, storeLoopProg, Event.toT, Prog.evalP,
    Prog.memU, bind_absent]

/-- The second result the return reads is the header's φ-node, read where the run stands before
the return's block. -/
theorem storeLoop_evalS (rest : List Visit) :
    storeLoopProg.evalS (storeLoopProg.trace (⟨6, 0⟩ :: rest)) (.load 6 3) =
      storeLoopProg.evalS (storeLoopProg.trace rest) (.phi 1) := by
  simp [Prog.trace_cons, Prog.blockTrace, Prog.events, storeLoopProg, Event.toT, Prog.evalS,
    Prog.memS]

/-- **No run of `storeLoopProg` returns the pair.** The pointer is the
join's φ-node, which is nil only on the edge from the exit, where it takes the
header's, and the second result is the header's φ-node of the same visit. The
header's two φ-nodes of one visit are `(&T{}, bad)` or `(nil, good)`. -/
theorem storeLoop_no_run : ¬ ∃ path, storeLoopProg.Returns path := by
  rintro ⟨path, hv, hh, ⟨v, hv1, hrep⟩, hS⟩
  rcases path with _ | ⟨v0, rest⟩
  · exact absurd hh (by decide)
  · have hb : v0.blk = 6 := hh
    obtain ⟨hk, hr⟩ := storeLoop_last hv hb
    cases hv with
    | cons hv' _ =>
      rcases rest with _ | ⟨w, rest5⟩
      · exact absurd hr (by decide)
      · have hw : w.blk = 5 := hr
        rcases storeLoop_join hv' hw with ⟨hk5, h3⟩ | ⟨hk5, h4⟩
        · rcases v0 with ⟨b0, k0⟩
          rcases w with ⟨b5, k5⟩
          simp only at hb hk hw hk5
          subst hb hk hw hk5
          cases hv' with
          | cons hv5 _ =>
            simp only [Prog.evalAlt, storeLoop_retP, storeLoop_retCheck, storeLoop_evalP, Check.apply, bind_absent] at hv1
            simp only [storeLoop_retS, storeLoop_evalS] at hS
            rw [Prog.evalP_trace_phi] at hv1
            rw [Prog.evalS_trace_phi] at hS
            simp [storeLoopProg, Prog.edges] at hv1 hS
            rw [bind_absent] at hv1
            rcases storeLoop_header rest5 hv5 v .bad hv1 hS with ⟨rfl, -⟩ | ⟨-, h⟩
            · exact absurd hrep (by decide)
            · exact absurd h (by decide)
        · rcases v0 with ⟨b0, k0⟩
          rcases w with ⟨b5, k5⟩
          simp only at hb hk hw hk5
          subst hb hk hw hk5
          simp only [Prog.evalAlt, storeLoop_retP, storeLoop_retCheck, storeLoop_evalP, Check.apply, bind_absent] at hv1
          rw [Prog.evalP_trace_phi] at hv1
          simp [storeLoopProg, Prog.edges, Prog.evalP, Check.apply] at hv1
          subst hv1
          exact absurd hrep (by decide)

/-- `pair` before issue #65 took the edges of the block of `g`'s φ first, else
of `p`'s, whatever the order of the two blocks: `pairGo` with `later` false,
as it still judges a pair of stores of two visits. -/
def Prog.reportsFirstBlock (prog : Prog) : Bool :=
  (pairGo prog false prog.fuel []
    { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS).1

/-- **Taking the block of `g`'s φ first is unsound, through stores too.**
`storeLoopProg` stores the join's φ-node and the header's φ-node, and passes
every clause of `Prog.wf` but `constOps`. The former rule reads the two along
edges of the header, and reports; no run returns the pair (issue #65). -/
theorem storeLoop_firstBlock_unsound :
    storeLoopProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", true), ("phiAfterStore", true), ("constOps", false)] ∧
      storeLoopProg.reportsFirstBlock = true ∧
      ¬ ∃ path, storeLoopProg.Returns path :=
  ⟨by decide, by decide, storeLoop_no_run⟩

/-- **The rule takes the later block, and is silent.** The join comes after
the header, so the rule takes the join's edges first, and reads the header's
two φ-nodes along one edge. -/
theorem storeLoop_silent :
    storeLoopProg.reports = false ∧ ¬ ∃ path, storeLoopProg.Returns path :=
  ⟨by decide, storeLoop_no_run⟩

/-! ## Two stores of different rounds

The rule of fe84761 took the later block for every pair, the values of two
stores too. A store reads its value where it runs, and two stores that the
walk of `pairStores` finds in different visits of blocks may run in
different rounds of a loop. Then neither block comes last, and the check
or the edge that the later block's rule reads belongs to another round. -/

/-- `pair` as fe84761 had it: the block of the later φ-node goes first for every pair, the
values of two stores of different visits too. -/
def pairGoAlwaysLater (prog : Prog) : Nat → List Key → Alt → SRef → Bool × List Key
  | 0, seen, _, _ => (false, seen)
  | fuel + 1, seen, p0, g =>
    let s := p0.settle
    if s.2 then (false, seen)
    else
      let p := s.1
      match prog.pairBlock true p g with
      | some blk =>
        let key : Key := (p.ref, g, p.flag)
        if key ∈ seen then (false, seen)
        else edgeLoop (pairGoAlwaysLater prog fuel) prog blk p g
          (List.range (prog.edges blk).length) (key :: seen)
      | none =>
        match prog.followedP p.ref, prog.followedS g with
        | some pl, some gl =>
          let key : Key := (p.ref, g, p.flag)
          if key ∈ seen then (false, seen)
          else prog.pairStores (fun seen _ pd gd =>
            match prog.storedU pd, prog.storedS gd with
            | some (op, chk), some sop =>
              pairGoAlwaysLater prog fuel seen { ref := op, check := chk, flag := p.flag } sop
            | _, _ => (false, seen)) pl gl (key :: seen)
        | _, _ => (prog.badP p && prog.badS g, seen)

def Prog.reportsAlwaysLater (prog : Prog) : Bool :=
  (pairGoAlwaysLater prog prog.fuel []
    { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS).1

/-- `SplitRounds` of internal/pair_mem_lean_gen_test.go:
```go
u, s = &T{}, false // u and s in memory, a defer loads them
x0, e := &T{}, true
for cond() {
    x := x0
    if cond() { x = &T{} }
    u = x
    if cond() { s = e }
    x0, e = nil, false
}
return
```
Blocks: 0 entry, 1 the loop's header (a φ-node of `x0` and of `e`), 2 its
body, 3 `x = &T{}`, 4 the join (a φ-node of `x`, and `u = x`), 5 `s = e`,
6 the latch, 7 the exit, with the loads. -/
def splitProg : Prog where
  blocks :=
  [ ⟨false, false, [], [.allocU, .allocS false, .storeU .lit .absent, .storeS .good]⟩,
    ⟨true, true, [⟨0, .lit, .absent, .bad⟩, ⟨6, .nilC, .absent, .good⟩], []⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩], []⟩,
    ⟨false, false, [⟨2, .out, .absent, .out⟩], []⟩,
    ⟨true, false, [⟨2, .phi 1, .absent, .out⟩, ⟨3, .lit, .absent, .out⟩],
      [.storeU (.phi 4) .absent]⟩,
    ⟨false, false, [⟨4, .out, .absent, .out⟩], [.storeS (.phi 1)]⟩,
    ⟨false, false, [⟨4, .out, .absent, .out⟩, ⟨5, .out, .absent, .out⟩], []⟩,
    ⟨false, false, [⟨1, .out, .absent, .out⟩], [.loadU, .loadS]⟩]
  ret := 7
  retP := .load 7 0
  retCheck := .absent
  retS := .load 7 1
  fu := true
  fs := true

/-- **The later block for every pair misses a run.** A run stores the bad `e` of the
first round into `s`, and the nil `x0` of the second round into `u`. The store of
`u` is in a later visit of block 4 than the store of `s`, but the rule of fe84761
read the two stored φ-nodes along one edge of block 4, then of the header: a pair
of one round, which is never both. -/
theorem split_alwaysLater_incomplete :
    splitProg.reportsAlwaysLater = false ∧ ∃ path, splitProg.Returns path :=
  ⟨by decide, Prog.search_sound (d := 11) .nil (by decide)⟩

/-- **The rule reports it.** The two stores are of different visits, so the rule
takes the block of the second result's φ-node first, as before issue #65. -/
theorem split_reported : splitProg.reports = true := by decide

end Molint.Memory
