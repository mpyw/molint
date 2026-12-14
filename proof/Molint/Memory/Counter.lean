import Molint.Memory.Search

/-!
# Counterexamples: the guards of the rule, and the rules it replaced

A theorem about what the rule reports is worth only as much as its
hypotheses, and a hypothesis that nothing contradicts may be one too many.
Each clause of `Prog.wf` that costs something has a program here that
passes every other clause and breaks it, which the rule reports and no run
returns. Each rule that `design/rules.md` rejects has a program that it
reports and that no run returns, and each guard of the rule that
`design/implementation.md` names has a program that a rule without it
misses.

Each program is the Go function of `leanMemFixedSource` in
internal/pair_mem_lean_gen_test.go, as the differential test reads it from
real SSA. The test holds the analyzer to the verdict of the theorem: the
rule reports it or not, the clause it breaks, and whether the search finds a
run.

| Rejected rule, guard, or clause                              | Theorem                |
| ------------------------------------------------------------ | ---------------------- |
| a load judged whole beside a φ-node (`pairing_load_whole`)   | `load_whole_unsound`   |
| a load read along the edge only in the φ-node's own block (the rule `pairStep` replaced) | `later_block_unsound` |
| each load of a bare return judged on its own (`pairing_bare_return`) | `bare_each_unsound` |
| the load that does not see a store after it (the `passed` guard) | `earlier_load_incomplete` |
| every store ever made counted, not the last (`result_zero_nokill`) | `nokill_unsound` |
| (clause `deadCheck`) `u == nil` on a load                    | `load_check_unsound`   |
| (clause `loadOperand`) a φ-node takes a load                 | `load_operand_unsound` |
| (clauses `loadOperand`, `constOps`) a store takes a load     | `restore_unsound`      |
| (clauses `phiAfterStore`, `constOps`) a store takes a φ-node after a branch store | `phi_after_store_unsound` |
| (clause `phiAfterStore`) a φ-node takes a φ-node after a branch store, every store a constant | `phi_chain_unsound` |
| a load stored back into its variable in a loop (issue #61)  | `storeBack_silent`, `storeBackNil_reported` |

These theorems replace the former specs `pairing_load_whole` and
`pairing_bare_return`, written in FSL and removed from the repository.
-/

namespace Molint.Memory

open Molint.Pairing (Check)

/-! ## The rejected rules -/

/-- The rule that judges a load whole beside a φ-node: some edge of the
φ-node brings the nil constant, and some store that reaches the load, along
any path, is bad. -/
def Prog.wholeReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .phi z, .load b i =>
    (prog.edges z).any (fun e => e.uop == .nilC) && prog.isS prog.wholeFuel [] (.load b i)
  | _, _ => false

/-- The rule that reads a load along the edge of a φ-node only when the
load stands in the φ-node's block, and judges it whole in any later block.
This is the rule `pairStep` replaced, which `design/implementation.md`
describes. -/
def Prog.sameBlockReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .phi z, .load b _ => if b = z then prog.reports else prog.wholeReports
  | _, _ => prog.reports

/-- The rule that judges each load of a bare return on its own: some store
that reaches the pointer's load is nil, and some store that reaches the
second result's load is bad, along any paths. -/
def Prog.eachReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .load b i, .load b' j =>
    prog.isP prog.wholeFuel [] (.load b i) .absent && prog.isS prog.wholeFuel [] (.load b' j)
  | _, _ => false

/-- The rule that counts every store ever made into the second result, not
the last one that reaches the load: the pointer is the nil constant, and
some store or the `Alloc` anywhere in the function stores the bad value. -/
def Prog.nokillReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .nilC, .load _ _ =>
    prog.blocks.any fun blk => blk.events.any fun e => e.intoS == some .bad
  | _, _ => false

/-- The rule that reads each load where the later one stands: the last
store into each variable before the later of two loads of one block. -/
def Prog.lateReports (prog : Prog) : Bool :=
  match prog.retP, prog.retS with
  | .load b i, .load b' j =>
    b == b' &&
      match prog.lastStore .u b (max i j), prog.lastStore .s b (max i j) with
      | some a, some c =>
        (prog.storedU ⟨b, a⟩).any (fun (op, _) => op == .nilC) && (prog.storedS ⟨b, c⟩).any (· == .bad)
      | _, _ => false
  | _, _ => false

/-! ## The programs -/

/-- `var s bool; defer func() { _ = s }(); var x *T; if c { x = nil } else { x = &T{}; s = true }; return x, s`.
The nil pointer comes with the good zero value, the bad value with an `&T{}`. -/
def wholeLoadProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [(.allocS false)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], []⟩,
    ⟨true, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .lit, .absent, .bad⟩], [.loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩]
  ret := 2
  retP := (.phi 2)
  retCheck := .absent
  retS := (.load 2 0)
  fu := false
  fs := true

/-- `WholeLoad` with an `if` between the join and the return, so that the load is in a block that the
φ-node's block dominates: `if cond() { keep(x) }; return x, s`. -/
def laterBlockProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [(.allocS false)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], []⟩,
    ⟨true, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .lit, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩, ⟨4, .nilC, .absent, .bad⟩], [.loadS]⟩]
  ret := 5
  retP := (.phi 2)
  retCheck := .absent
  retS := (.load 5 0)
  fu := false
  fs := true

/-- `u = &T{}; if c { u = nil } else { s = true }; return` in a function with a defer.
The nil pointer comes with the good zero value, the bad value with an `&T{}`. -/
def bareEachProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false), (.storeU .lit .absent)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeU .nilC .absent)]⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [.loadU, .loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩]
  ret := 2
  retP := (.load 2 0)
  retCheck := .absent
  retS := (.load 2 1)
  fu := true
  fs := true

/-- `s = true; e := s; s = false; return u, e` in a function with a defer: `u` is the nil zero,
`e` the bad value `s` held when it was loaded, and `s` is stored good after the load. -/
def earlyLoadProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false), (.storeS .bad), .loadS, (.storeS .good), .loadU]⟩]
  ret := 0
  retP := (.load 0 5)
  retCheck := .absent
  retS := (.load 0 3)
  fu := true
  fs := true

/-- `var s error; defer func() { _ = s }(); s = &E{}; return nil, s`: the store kills the zero value
that the load would otherwise read. -/
def noKillProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [(.allocS true), (.storeS .good), .loadS]⟩]
  ret := 0
  retP := .nilC
  retCheck := .absent
  retS := (.load 0 2)
  fu := false
  fs := true

/-- `u := &T{}; s := true; defer ...; x := u; if x == nil { return x, s }`: the check on the load is dead,
since every store brings an `&T{}`. -/
def loadCheckProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.storeU .lit .absent), (.allocS false), (.storeS .bad), .loadU]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [.loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], []⟩]
  ret := 1
  retP := (.load 0 4)
  retCheck := .isNil
  retS := (.load 1 0)
  fu := true
  fs := true

/-- A φ-node of the second result takes a load: `u = &T{}; if c { u = nil } else { s = true }; e := s;
var f bool; if cond() { f = e }; return u, f`. -/
def loadOperandProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false), (.storeU .lit .absent)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeU .nilC .absent)]⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [.loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩], []⟩,
    ⟨false, true, [⟨2, .nilC, .absent, .good⟩, ⟨4, .nilC, .absent, (.load 2 0)⟩], [.loadU]⟩]
  ret := 5
  retP := (.load 5 0)
  retCheck := .absent
  retS := (.phi 5)
  fu := true
  fs := true

/-- A store takes a load: `u = &T{}; if c { u = nil } else { s = true }; e := s; s = e; return u, s`. -/
def restoreProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false), (.storeU .lit .absent)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeU .nilC .absent)]⟩,
    ⟨false, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [.loadS, (.storeS (.load 2 0)), .loadU, .loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩]
  ret := 2
  retP := (.load 2 2)
  retCheck := .absent
  retS := (.load 2 3)
  fu := true
  fs := true

/-- A store takes a φ-node whose block comes after a store on a branch:
`var x *T; if c { s = true; x = &T{} } else { x = nil }; u = x; return u, s`. -/
def phiAfterStoreProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [.allocU, (.allocS false)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .bad)]⟩,
    ⟨true, false, [⟨1, .lit, .absent, .bad⟩, ⟨3, .nilC, .absent, .bad⟩], [(.storeU (.phi 2) .absent), .loadU, .loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], []⟩]
  ret := 2
  retP := (.load 2 1)
  retCheck := .absent
  retS := (.load 2 2)
  fu := true
  fs := true

/-- A φ-node takes a φ-node whose block comes after a store on a branch:
`var s error; var x *T; if c { s = &E{}; x = nil } else { x = &T{} };
var y *T; if cond() { y = x } else { y = &T{} }; return y, s`. -/
def phiChainProg : Prog where
  blocks :=
  [
    ⟨false, false, [], [(.allocS true)]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], [(.storeS .good)]⟩,
    ⟨true, false, [⟨1, .nilC, .absent, .bad⟩, ⟨3, .lit, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩], []⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩], []⟩,
    ⟨true, false, [⟨4, (.phi 2), .absent, .bad⟩, ⟨6, .lit, .absent, .bad⟩], [.loadS]⟩,
    ⟨false, false, [⟨2, .nilC, .absent, .bad⟩], []⟩]
  ret := 5
  retP := (.phi 5)
  retCheck := .absent
  retS := (.load 5 0)
  fu := false
  fs := true

/-! ## The theorems -/

/-- **A load judged whole beside a φ-node is unsound.** The rule that asks
for a nil edge and a bad store reports `WholeLoad`, and no run returns the
pair: the nil comes with the good zero, the bad store with an `&T{}`. The
rule of this project pairs the load with each edge, and is silent. -/
theorem load_whole_unsound :
    wholeLoadProg.wf = true ∧ wholeLoadProg.wholeReports = true ∧
      wholeLoadProg.reports = false ∧ ¬ ∃ path, wholeLoadProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1].getD b 0) (d := 2)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A load is read along the edge when the φ-node's block only dominates
it.** The rule that reads the load along the edge only in the φ-node's own
block judges `LaterBlock` whole, and reports it. No run returns the pair. The
rule of this project reads the stores along the edge, and is silent. -/
theorem later_block_unsound :
    laterBlockProg.wf = true ∧ laterBlockProg.sameBlockReports = true ∧
      laterBlockProg.reports = false ∧ ¬ ∃ path, laterBlockProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1, 3, 4].getD b 0) (d := 4)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **Each load of a bare return judged on its own is unsound.** The rule
that asks whether some store reaching each load is bad reports `BareEach`,
and no run returns the pair: the nil store and the bad store are on two
branches. -/
theorem bare_each_unsound :
    bareEachProg.wf = true ∧ bareEachProg.eachReports = true ∧
      bareEachProg.reports = false ∧ ¬ ∃ path, bareEachProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1].getD b 0) (d := 2)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **The load that does not see a store after it is read there, by the
walk's `passed` guard.** The rule that reads each variable at the later load
misses `EarlyLoad`, which a run returns: `s` was bad when `e` loaded it. -/
theorem earlier_load_incomplete :
    earlyLoadProg.wf = true ∧ earlyLoadProg.reports = true ∧
      earlyLoadProg.lateReports = false ∧ ∃ path, earlyLoadProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.search_sound (d := 0) .nil (by decide)

/-- **A rule that counts every store ever made is unsound.** The zero value
of `s` is bad, and `NoKill` stores a good value before the load, so the load
reads the good one. The rule that counts the zero reports it, and no run
returns the pair. The rule of this project reads the stores that reach the
load, and the store kills the zero. -/
theorem nokill_unsound :
    noKillProg.wf = true ∧ noKillProg.nokillReports = true ∧
      noKillProg.reports = false ∧ ¬ ∃ path, noKillProg.Returns path := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0].getD b 0) (d := 0)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A nil check on a load is unsound.** The rule takes a load checked nil
for the constant nil, whatever the stores say; every store of `LoadCheck`
brings an `&T{}`, so no run passes the check. -/
theorem load_check_unsound :
    loadCheckProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", false), ("loadOperand", true), ("phiAfterStore", true), ("constOps", true)] ∧
      loadCheckProg.reports = true ∧ ¬ ∃ path, loadCheckProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 1].getD b 0) (d := 1)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A φ-node that takes a load is unsound.** The rule judges the load
whole, while the nil store it pairs it with was found on one branch. -/
theorem load_operand_unsound :
    loadOperandProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", false), ("phiAfterStore", true), ("constOps", true)] ∧
      loadOperandProg.reports = true ∧ ¬ ∃ path, loadOperandProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1, 3, 4].getD b 0) (d := 4)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A store that takes a load is unsound.** The rule judges the stored
load whole, while the nil store it pairs it with was found on one branch. -/
theorem restore_unsound :
    restoreProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", false), ("phiAfterStore", true), ("constOps", false)] ∧
      restoreProg.reports = true ∧ ¬ ∃ path, restoreProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1].getD b 0) (d := 2)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A store of a φ-node after a branch store is unsound.** The rule reads
the φ-node's edges without asking which arm the bad store came from: the nil
edge is the other arm. The program breaks `constOps` too, so that
`phi_chain_unsound` is what shows `phiAfterStore` is needed. -/
theorem phi_after_store_unsound :
    phiAfterStoreProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", true), ("phiAfterStore", false), ("constOps", false)] ∧
      phiAfterStoreProg.reports = true ∧ ¬ ∃ path, phiAfterStoreProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1].getD b 0) (d := 2)
    (by decide) (by decide) rfl (by decide) (by decide)

/-- **A φ-node that takes a φ-node after a branch store is unsound, even when every store
is a constant.** The rule reads the load along the edge of the return's φ-node as the stores
that reach the join, the good one and the bad one, and the join's φ-node along its own edges
as the nil of the branch that stored the good one: the pair is no run. -/
theorem phi_chain_unsound :
    phiChainProg.wfParts = [("shape", true), ("placed", true), ("alloc", true), ("coherent", true),
      ("deadCheck", true), ("loadOperand", true), ("phiAfterStore", false), ("constOps", true)] ∧
      phiChainProg.reports = true ∧ ¬ ∃ path, phiChainProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  exact Prog.no_run_of_search (r := fun b => [0, 1, 2, 1, 3, 4, 3].getD b 0) (d := 4)
    (by decide) (by decide) rfl (by decide) (by decide)

/-! ## A store back in a loop (issue #61)

`x := u; u = x` in a loop stores the load's own value back. The stores that
reach the load include that store-back, so judging the load meets the load
again. The Go tracer once recursed without end there, and so did the pairing
walk for a pair of such loads. Both now keep the loads and pairs being judged,
and take a cycle back to one as bringing nothing, as for a φ-node. This port
bounds the depth by fuel instead (`Prog.wholeFuel`, `Prog.fuel`), which gives
the same verdict, since a value is bad on some run when it is bad along a
chain of stores that repeats no load. The two programs fail `loadOperand` and
`constOps`, so no soundness theorem covers them: these theorems give the
verdict, and `TestMemoryPairingAgreesWithLean` holds the analyzer to it on
`StoreBack` and `StoreBackNil` and on the generated store-backs in loops. -/

/-- `u = &T{}; s = true; for cond() { x := u; u = x }; return`, with a
`defer` that keeps `u` and `s` in memory. Block 1 is the loop body, 3 its
header, 2 the exit. -/
def storeBackProg : Prog where
  blocks :=
  [ ⟨false, false, [], [.allocU, .allocS false, .storeU .lit .absent, .storeS .bad]⟩,
    ⟨false, false, [⟨3, .nilC, .absent, .bad⟩], [.loadU, .storeU (.load 1 0) .absent]⟩,
    ⟨false, false, [⟨3, .nilC, .absent, .bad⟩], [.loadU, .loadS]⟩,
    ⟨false, false, [⟨0, .nilC, .absent, .bad⟩, ⟨1, .nilC, .absent, .bad⟩], []⟩]
  ret := 2
  retP := .load 2 0
  retCheck := .absent
  retS := .load 2 1
  fu := true
  fs := true

/-- **The store-back of `&T{}` is not reported.** -/
theorem storeBack_silent : storeBackProg.reports = false := by decide

/-- The same with no `u = &T{}`: `u` is nil before the loop, and the
store-back keeps it. -/
def storeBackNilProg : Prog :=
  { storeBackProg with
    blocks := [⟨false, false, [], [.allocU, .allocS false, .storeS .bad]⟩] ++ storeBackProg.blocks.drop 1 }

/-- **The store-back of nil is reported, and a run returns the pair**: the
loop runs no round. -/
theorem storeBackNil_reported :
    storeBackNilProg.reports = true ∧ ∃ path, storeBackNilProg.Returns path := by
  refine ⟨by decide, ?_⟩
  exact Prog.search_sound (d := 3) .nil (by decide)

end Molint.Memory
