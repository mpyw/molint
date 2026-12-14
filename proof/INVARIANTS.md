# Invariants

This file lists what the pairing rule of `return-nil` relies on, and how each item is checked. It covers `internal/flow/pair.go`, `internal/flow/store.go`, `proof/Molint/Pairing/` (families S, P, G) and `proof/Molint/Memory/` (family M). Later slices add their own sections after these. The former FSL claim that every run returning the pair is reported (G2) is now P10.

## Status key

| Status | Meaning |
| --- | --- |
| Lean | A theorem in `proof/Molint/Pairing` or `proof/Molint/Memory` states it |
| Lean + diff | A theorem states it, and `TestPairingAgreesWithLean` holds the Go code to the Lean port on generated functions |
| Diff | Only the differential test checks it: the extractor reads each generated function's real SSA and skips or fails what is outside the model |
| Out of scope | Not checked here, for the reason given |
| Open | Nothing checks it. The row says what would |

## How the links chain

1. **Lean proves the rule.** `Prog.reports_sound` says a report means some run returns the nil pointer with the bad second result, and `Prog.reports_complete` says every such run is reported. `proof/verify.sh` builds every file and fails when a theorem rests on an axiom beyond Lean's standard three.
2. **The diff test ties the port to Go.** `internal/pair_lean_test.go` generates functions, reads each return's SSA into the model, and asks `proof/Main.lean` whether it reports. The answer must be the analyzer's, for every return compared. A shape that is never generated fails the test.
3. **The extractor ties the model to `go/ssa`.** It fails or skips a function that leaves the model, and counts what it skips. Nothing here proves `go/ssa`.
4. **Controls show each check can fail.** `scripts/controls.sh` seeds a bug, runs the check, and fails if the check still passes.

## What each theorem assumes

| id | statement | status | evidence |
| --- | --- | --- | --- |
| S1 | A block has at most one φ of the pointer and one of the second result | Diff | `findPhis` skips a function with two, "two φs in a block" |
| S2 | A pointer operand is the nil constant, an allocation, a call result, a parameter, or a φ. A second operand is a constant, an error made from a concrete value, a call result, a parameter, or a φ | Diff | `pointer` and `second` skip any other kind, by name |
| S3 | A nil check on the pointer is on an edge into a block with a φ of it, about the operand that edge brings, or at the return, about the returned value | Diff | `holdEdges` and `prog` skip a function with another check, "a pointer is checked outside a φ operand". 33% of the generated returns are skipped, and the test fails above 40%. G6 says what the skip hides |
| S4 | A value that is not a φ has one check, wherever the analyzer meets it | Diff | `hold` skips "a value is checked differently in two slots" |
| S5 | The trailing `error` is never checked | Diff | `checkedError` skips it. The analyzer's bool tracer counts no check |
| S6 | `Prog.wf`: every block is reached from the entry, every φ operand names a φ that some run visits first, the two results are φs of one block, no check is dead | Lean + diff | `Prog.wf` is decidable. The test asks the model for it on every program. Soundness needs every clause. Completeness reads the coherence and placement clauses, and not the other two. `incoherent_incomplete` shows the coherence clause is needed for completeness. The rule of issue #65 reported a program with no run, so the clause was needed for soundness too (`firstBlock_unsound`). The rule now takes the block of the later φ when both values are read at one point, and that program is silent (`mismatched_silent`). The proofs still assume the clause: a proof without it is not written, and the differential test and the oracle hold the rule on programs that fail it. `dead_check_unsound` shows the dead-check clause is needed for soundness |
| S7 | The extractor reads checks through `nilcheck.OnEdge` and `nilcheck.At`, the code the analyzer reads them with | Open | A bug in `internal/nilcheck` is invisible to this test. An independent reader of the branch conditions would close it |

## What is proved

| id | statement | status | evidence |
| --- | --- | --- | --- |
| P1 | On a program that passes `Prog.wf`, a report means some run returns a nil pointer with the bad second result, whatever its loops | Lean | `Prog.reports_sound`, `pairGo_sound` |
| P2 | A pointer that is `&T{}` or from outside is never reported, with no `u == nil` on it | Lean | `Prog.silent_pointer_outside` |
| P3 | A second result that is a good value, or from outside, is never reported | Lean | `Prog.silent_second_outside` |
| P4 | A program with no nil constant and no `u == nil`, or with no bad second value, is never reported | Lean | `Prog.silent_no_nil`, `Prog.silent_no_bad` |
| P5 | A loop that needs two rounds is reported and returns the pair | Lean | `two_rounds` |
| P6 | The rule that judges the pointer and the second result apart is unsound | Lean | `naive_unsound` |
| P7 | The rule that judges an earlier block whole is unsound | Lean | `nonrecursive_unsound` |
| P8 | `u == nil` on `&T{}` is reported, and no run takes the branch (`ASSUME-2`) | Lean | `dead_check_unsound` |
| P10 | **Completeness.** On a program that passes `Prog.wf`, every run that returns a reported nil pointer with the bad second result is reported, whatever its loops. With P1 the verdict is exactly "some run returns the pair" (`Prog.reports_iff`) | Lean | `Prog.reports_complete`, `reaches_of_run`, `pairGo_complete` |
| P11 | Without the coherence clause, the rule also misses a run: `u` and `err` are φs of different blocks, one read at the latest visit and one at an earlier visit | Lean | `incoherent_incomplete` |
| P9 | The Lean port is the Go rule | Diff | `TestPairingAgreesWithLean` compares the verdict for each return. `scripts/controls.sh` seeds six bugs in the port and ten in the Go code |

## Gaps

| id | statement | status | evidence |
| --- | --- | --- | --- |
| G1 | Two φs of different blocks were reported although no run returns the pair ([#65](https://github.com/mpyw/molint/issues/65)) | Lean + diff | Fixed. `pair` took the edges of the block of the second result's φ first, so it read the pointer's φ at an earlier visit than its own. It now takes the block of the φ that comes later, the one the other's block dominates (`pairBlock`), when both values are read at one point (M13). `firstBlock_unsound` proves the former rule reports `Mismatched` with no run, and `mismatched_silent` that the rule does not. The test holds the analyzer to `Mismatched`, and the oracle fails on any report with no run, with no exception for a program that fails `Prog.wf` |
| G3 | Branches are independent: a check on one value says nothing of another (`ASSUME-1`) | Out of scope | The former spec `nil_value_correlated.fsl` was the gap. The run model applies a check only to the value it is about |
| G4 | Loads and stores of a variable that SSA does not lift (a defer, a closure, an address taken) | Diff | Family M models one pointer variable and one second-result variable. The rejected rules `pairing_load_whole` and `pairing_bare_return` are theorems (M3). That the rule is exact where it should be is proved: it reports exactly when some run returns the pair, on a program that passes `Prog.wf` (M5, M6). Two variables of one type are not modelled. The loads of one variable are the local store section below, and the return store is family R |
| G5 | `go/ssa` builds the graph and the φs as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |
| G6 | A check on a value that an edge carries, and that is no φ operand, is read by the analyzer and not by the model | Open | 28 of the skipped programs disagree with the model when the skip is lifted. The smallest is `u := f(); s := h(); if u != nil { s = true } else { s = true }; return u, s`: the analyzer reports the else edge, where `u` is nil, and the model has no check there. Widening the model to carried values would close it |

## The return store

A `return V` in a function with a defer stores `V` into the result variable, runs the deferred calls, and loads it. This section covers `flow.Returns` and `returnStored` in `internal/flow/return.go`, and `proof/Molint/ReturnStore/`. `Prog.reports` reads the stored operand and nothing else. The run stores it, applies each deferred literal in order, and loads the variable.

| id | statement | status | evidence |
| --- | --- | --- | --- |
| R1 | A return with operands is judged on the value it stores, whatever a deferred literal does afterwards | Lean + diff | `Prog.reports`. `TestReturnStoreAgreesWithLean` reads the real SSA of every function of the shape, `defer ...; return V` with up to two literals, and holds the analyzer to the model |
| R2 | With no literal that writes the result variable, a report is exact: some run returns the nil constant if and only if the rule reports | Lean | `reports_iff_returns_nil` |
| R3 | The verdict and the returned nil agree for every stored operand exactly when no literal writes the variable. Where one writes, the run no longer depends on what the return stored | Lean | `agree_iff_no_writes`, `returns_independent`. The test asks the model's own run for each function and holds it to R3 |
| R4 | Accepted gap, a false report: `defer func() { p = &T{} }(); return nil` is reported and the caller gets a non-nil pointer | Lean | `report_not_returned` |
| R5 | Accepted gap, a miss: `defer func() { p = nil }(); return &T{}` is not reported and the caller gets nil | Lean | `nil_not_reported` |
| RS1 | The stored value is the nil constant, an allocation or a call's result. A literal stores one value into the result, or only loads it. The code is straight-line | Diff | `leanRSProgOf` fails or skips a function outside it. The generator is exhaustive over the shape, and the test fails when it compares fewer than all |
| RS2 | A stored value that is a φ, a load or a checked value is judged as a nil value | Out of scope | The nil value rule judges it (roadmap #53) |
| RS3 | A bare return, which stores nothing and loads the variable | Out of scope | A literal that stores into the variable keeps it from being followed. The loads of a local that is not lifted are a later slice (roadmap #53) |

## Nil value rule

This section covers `Tracer.Is` in `internal/flow/tracer.go` and `proof/Molint/NilValue/`. The rules `return-nil`, `field-nil-store`, `wrap-nil` and `unwrap-nil` read it. The status key above applies. The model does not mention nil: it speaks of a *bad constant*, which is nil here and the zero `mo.Result` for `result-zero`, so a rule that runs the same tracer on another constant can reuse the model, the rule, the run and the proofs.

### What each theorem assumes (nil value)

| id | statement | status | evidence |
| --- | --- | --- | --- |
| NS1 | A φ operand and the returned value are the nil constant, an allocation (`&T{}`), a call result, a parameter, or a φ | Diff | `leanNilRef` skips any other kind, by name, and the test counts the skips (none are generated) |
| NS2 | A φ has one operand per incoming edge, in the order of the block's predecessors. A block may have any number of φs | Diff | The extractor reads `Phi.Edges` and `Block.Preds` as they are |
| NS3 | The checks the rule reads are those of `nilcheck.OnEdge` (on a φ edge, about its operand) and `nilcheck.At` (at the use). It reads no other | Diff | The extractor reads them through the same functions. S7 applies: a bug in `internal/nilcheck` is invisible to this test |
| NS4 | `Prog.wf`: every block is reached from the entry, every φ operand is placed (its block reaches the edge it comes in on), no check `v == nil` is dead | Lean + diff | `Prog.wf` is decidable. The Go test holds the model's answer to its own oracle: `wf` is false exactly when a program has a dead check. `dead_check_unsound` and `dead_check_phi_unsound` show that the last clause is needed |
| NS5 | The function has no conversion between pointer types, and no load or store of a variable that SSA does not lift | Out of scope | The extractor skips both. Loads and stores are the memory model of another slice (roadmap #53). A conversion is seen through by the Go tracer and not modelled |

### What is proved (nil value)

| id | statement | status | evidence |
| --- | --- | --- | --- |
| NP1 | On a program that passes `Prog.wf`, a report means some run reaches the use with the bad constant, or with a value from outside that passed a check `v == bad` | Lean | `Prog.reports_sound`, `isBadGo_sound` |
| NP2 | Every such run is reported, on any program, with no `Prog.wf` | Lean | `Prog.reports_complete`, `isBadGo_of_via` |
| NP3 | On a program that passes `Prog.wf`, the rule reports exactly when such a run exists | Lean | `Prog.reports_iff` |
| NP4 | A value that is built or from outside is never reported with no check `v == bad` on it. A value checked `!= bad` at the use is never reported. A program with no bad constant and no check `v == bad` is never reported | Lean | `Prog.silent_value_outside`, `Prog.silent_checked_notBad`, `Prog.silent_no_bad` |
| NP5 | The rule that does not follow φs misses a bad value that a branch makes | Lean | `nophi_incomplete` |
| NP6 | The rule that follows φs to a fixed depth misses a bad value that needs more rounds | Lean | `shallow_incomplete` |
| NP7 | The rule that ignores the checks on the way reports a program that no run returns | Lean | `nocheck_unsound` |
| NP8 | `v == bad` on a built value, or on a φ that no run makes bad, is reported although no run takes the branch | Lean | `dead_check_unsound`, `dead_check_phi_unsound`, `deadCheckPhi_value` |
| NP9 | The Lean port is the Go rule, memo included | Diff | `TestNilValueAgreesWithLean` compares the verdict for each return of every generated function, with one tracer shared by the returns of a function as in `checkReturnNil`. `scripts/controls.sh` seeds six bugs in the Go rule, six in the port and two in the proofs |

### Gaps (nil value)

| id | statement | status | evidence |
| --- | --- | --- | --- |
| NG1 | Branches are independent: a check on one value says nothing of another (`ASSUME-1`, the former `nil_value_correlated.fsl`) | Lean | `correlated_unsound` proves the rule reports a program, and the independent-run model has a run that returns, and no run whose branch conditions agree returns (`Consistent`). The rule stays as it is: the accepted gap |
| NG2 | `Tracer.decided` and `Tracer.assumed`, the memo that avoids judging a φ twice, are not in the proofs | Diff | The port leaves them out, since they only skip repeated work. The test holds the real tracer to the port on random functions with several returns, and on `Memo3`, a fixed program: a seeded bug that keeps a not-bad answer after a cycle was assumed is caught by it, and by one of 28373 random programs besides |
| NG3 | A conversion between pointer types (`ssa.ChangeType`) is seen through, and the loads of a variable that SSA does not lift are followed through its stores | Out of scope | Not modelled. The memory model of a later slice covers loads (roadmap #53) |
| NG4 | A program with a dead check is reported although no run returns it | Lean | `dead_check_unsound` and `dead_check_phi_unsound`. The Go rule counts `v == nil` as nil whatever `v` is, by design. 15% of the generated programs have a dead check, and the test holds the port to the Go rule on them as on the rest |
| NG5 | `go/ssa` builds the graph and the φs as the model reads them | Out of scope | G5 applies. The extractor reads the builder's output on every generated program |

## result-zero, a lifted variable

`result-zero` (`checkResultZero` in `internal/resultzero.go`) runs the tracer of the nil value rule with the zero `mo.Result` in place of nil: `flow.CheckingTracer(isResultZero)`. It has no model of its own. `proof/Molint/NilValue/` speaks of a bad constant, and `TestResultZeroAgreesWithLean` is `TestNilValueAgreesWithLean` in the dialect of `mo.Result`. The status key above applies, and NS1 to NS5 and NG1 to NG5 hold for it with "the zero Result" for "nil".

| id | statement | status | evidence |
| --- | --- | --- | --- |
| Z1 | On a program that passes `Prog.wf`, a report means some run uses the zero constant, or a value from outside that passed a comparison with it. Every such run is reported (the former `ReportMeansAZeroIsUsed` and `ZeroUseIsReported`) | Lean + diff | `Prog.reports_sound`, `Prog.reports_complete`, `Prog.reports_iff`, at `bad` = the zero Result. The test reads the real SSA of 28376 returns of `mo.Result` into the model and holds `checkResultZero` to it. Every generated function, with the same seeds and floors as the nil test, is written with `mo.Result[int]`, `mo.Ok(2)` for a built value, `f()` for a value from outside, and `(mo.Result[int]{})` for the zero |
| Z2 | A comparison with the zero Result on the way stops a zero. A rule that does not count comparisons reports a program no run returns (the former `result_zero_nocheck`) | Lean + diff | `nocheck_unsound`, at the same `bad`. Edges and uses checked against the zero are most of the generated shapes, and the floors hold |
| Z3 | A φ judged for one return is judged again for the next as it would be alone (the memo) | Diff | NG2 applies. The result dialect has its own run of the generated programs with several returns |
| Z4 | A value is built (`mo.Ok(v)`, `mo.Err(e)`) when it is a call to one of them, and from outside when it is any other call or a parameter. A conversion, a field, an `Extract` or any other value is outside the model | Diff | `leanIsMoBuilder` and the `leaf` of `leanNilResult`. The extractor skips the rest by name, and the test counts the skips, none generated |
| Z5 | What a use is: a return, an argument, a store into a field or element, a send, a map update, a conversion to an interface. A comparison is not | Out of scope | The Go list is a lookup (the former spec said the same). The test judges returns only. The fixtures of `testdata/src/resultzero` hold the rest |
| Z6 | An overwrite before the use kills a zero stored earlier (the former `result_zero_nokill`) | Out of scope | For a lifted variable go/ssa makes the overwrite the value at the use, so the φ model has nothing to kill (G5). The last-store claim for a variable SSA does not lift is the memory model's |
| Z7 | A store into a variable whose address escaped before it, and the loads that read it | Lean + diff | In its own section when the PR that proves it lands (the former `result_zero_escape`) |


## Family M: loads and stores of a variable SSA does not lift

The model is `proof/Molint/Memory/`. It extends the program with one pointer variable and one second-result variable, each kept in memory or lifted, and the events on them: the `Alloc` as a store of the zero value, stores with the check at the store, and loads, which are operands. A load reads the last store before it in the run's trace (`Prog.evalP`, `Prog.evalS`), apart from the rule. `TestMemoryPairingAgreesWithLean` generates functions with a named result and a `defer`, or a captured local, reads each return from real SSA, and compares three things: the analyzer with the Lean port, `Prog.wfParts` with a second computation in Go, and, on a program that passes `Prog.wf`, the port with a bounded search over runs.

| id | statement | status | evidence |
| --- | --- | --- | --- |
| M1 | The model reads each generated function the way go/ssa builds it: one `Alloc` per variable in the entry block, loads as operands, and the stores and loads of a return's epilogue (the copy of the results into a function with a `defer`) are not events | Diff | `leanMemFn` and `epilogue`. A program that breaks it fails the `shape`, `placed` or `alloc` clause, which the test requires of every program it compares |
| M2 | The Lean port is the Go rule for the stores: `pairStep`, `pairStoresOnEdge`, `pairFollowedLoad`, `pairStores`, `pairLoadBefore`, `pairStoresFrom` | Diff | The analyzer's verdict equals the port's on every program compared, 19,178 of 21,837 in the last run. `scripts/controls.sh` seeds nine bugs in the Go code and seven in the port |
| M3 | A load judged whole beside a φ is unsound, a load read along the edge only in the φ's own block is unsound, each load of a bare return judged on its own is unsound, and a rule that counts every store ever made is unsound. They replace the specs `pairing_load_whole`, `pairing_bare_return` and `result_zero_nokill` | Lean | `load_whole_unsound`, `later_block_unsound`, `bare_each_unsound`, `nokill_unsound` |
| M4 | Each guard of the walks is needed. The earlier load does not see a store after it (`passed`): a rule that reads both variables at the later load misses a run. The load that comes first on every path is not walked as the later one (`pairLoadBefore`): walking it reports a pair no run returns, in a loop. A load is read along the edge only where the φ's block dominates it (`pairStep`): reading it along the edge misses a run, in a loop | Lean | `earlier_load_incomplete`, `loop_loads_unsound`, `loop_load_incomplete`. The guard that walks both orders when neither load comes first is needed only on a program with a load as an operand, which `Prog.wf` leaves out (`loadOperand`), so the differential test holds it (floor "neither dominates") |
| M5 | **Soundness.** On a program that passes `Memory.Prog.wf`, a report means some run returns the pair | Lean | `Memory.Prog.reports_sound`, by `pairGo_sound` (induction on the fuel of the rule), `sat_of_step_gload` and `sat_of_step_pload` (a φ paired with a load along an edge) and `pairStores_sound` (two loads walked back). Proved on the class that `Prog.wf` now describes: the first version of `wf` was too weak, and the proof found three programs the rule reports with no run (`phi_not_dominating_unsound`, `dead_phi_check_unsound`, and the program of M12), which the differential test never generated. `placed` now asks a φ to dominate its use, and `constOps` asks every store to take a constant |
| M6 | **Completeness.** On a program that passes `Memory.Prog.wf`, a run that returns the pair is reported. With M5 the verdict is exactly "some run returns the pair" | Lean | `Memory.Prog.reports_complete`, `Memory.Prog.reports_iff`, by `reaches_of_run` (a run is a chain of the rule's steps: the latest visit of a φ-node's block names the edge, and a load beside it is read as the store the run reads, `Prog.load_value_u`, `Prog.load_value_edge_u`, `Prog.pair_value`), by `pairGo_complete` (a search that returns `false` leaves a closed set of keys, so the `seen` set prunes no run, and `Prog.fuel` is never used up), and by the walks: `Prog.storesBefore_complete`, `Prog.storesOnEdge_complete_reads` and `Prog.pairStores_complete` say that the sets of blocks and of states they keep prune no path and that their fuel is enough. The differential test still compares the verdict with a search over runs on every generated program, which holds the Go rule to the same claim |
| M7 | Each clause of `Memory.Prog.wf` that costs something is needed: a dead `u == nil` on a load, a load as a φ or store operand, a φ operand that comes after a store on a branch, a store of a φ or of a load, a φ that does not dominate its use | Lean | `load_check_unsound`, `load_operand_unsound`, `restore_unsound`, `phi_after_store_unsound`, `phi_chain_unsound` (a φ that takes a φ after a branch store, every store a constant), `phi_not_dominating_unsound`, `dead_phi_check_unsound`. A loop with a store and a φ is a case of `phiAfterStore`, found by the test and not a theorem, since a loop needs a proof by invariant |
| M8 | A pointer or second result that is a load of a variable that is not followed is never reported, and a second result stored only good values and values from outside is never reported | Lean | `silent_unfollowed_pointer`, `silent_unfollowed_second`, `silent_quiet_second` |
| M9 | `shape`, `placed` and `alloc` hold of what go/ssa builds. `coherent`, `deadCheck`, `loadOperand`, `phiAfterStore` and `constOps` say what the rule is sound on, and the Lean answer for them is the Go answer. `placed` asks a φ to dominate its use, which go/ssa guarantees and the test requires of every program | Diff | `leanMemClauses` fails the test when `Prog.wfParts` and the second computation in Go differ on any program, and when `shape`, `placed` or `alloc` is false |
| M10 | The extractor reads only a function of one pointer variable and one second-result variable in memory, with at most one φ of each in a block | Diff | The test skips the rest by name and counts it: 12% of the generated programs, with a limit of 40% |
| M11 | `Tracer.Is` and `Tracer.load` recursed without end on a variable that a loop stores a load of: `u = &T{}; for cond() { x := u; u = x }; return` in a function with a `defer` and a named result ([#61](https://github.com/mpyw/molint/issues/61)). `pair` did the same through `pairStores` | Lean + diff | Fixed. `Tracer.load` keeps the loads being judged, and `pair` the pairs of loads, and a cycle back to one brings nothing, as a cycle back to a φ does. A cycle counts as assumed, so no answer that rests on it is kept. The Lean port keeps the same sets (`lv` of `Prog.isP` and `Prog.isS`, and the key of a pair of loads in `pairGo`), and the proofs of soundness and completeness hold with them. `storeBack_silent` and `storeBackNil_reported` give the verdict on the issue's program, and the test holds the analyzer to it (`StoreBack`, `StoreBackNil`). The generator now writes stores of a temporary in loops, with a floor for each kind. The fixtures `PairStoreBackInLoop` and `LoadCycle` hold the analyzer too |
| M12 | Two φs of different blocks that are stored into the variables and loaded were reported although no run returns the pair: the store form of G1 ([#65](https://github.com/mpyw/molint/issues/65)) | Lean + diff | Fixed with G1. `storeLoop_firstBlock_unsound` proves the former rule reports the program with no run, and `storeLoop_silent` that the rule does not. `Prog.wf` still leaves it out with `constOps`, so `reports_sound` does not cover it. The test holds the analyzer to it with `StoredPhis` and a floor |
| M13 | The fix of G1 missed a pair: `u` and `s` hold φs of two blocks, stored in different blocks of a loop, so a run may store them in different rounds (`SplitRounds`, the fixture `Split`) | Lean + diff | Fixed. The later φ's block is right only when both values are read at one point: at the return, or two stores that the walk finds in one visit of one block. A pair of two stores of different visits is judged in the order before #65, with a `seen` set of its own. `split_alwaysLater_incomplete` proves that the first fix misses a run of `SplitRounds`, and `split_reported` that the rule reports it. `Prog.wf` leaves it out with `constOps`, so `reports_complete` does not cover it. The test holds the analyzer to `SplitRounds`, and the generator writes the loop with values of its own, with a floor. Open: a pair of two stores of different visits is judged as `main` judged it. The oracle finds no report on such a pair that no run returns. The mirror of `SplitRounds`, with the second result copied into the temporary and the pointer stored on the branch, is missed, by `main` too. The generator does not write it |

Shapes that the test holds a floor for: stores in loops, an `if` before and after a load, a load in a later block than a φ, the second result loaded early and stored after (and the pointer), both loads dominating or neither, an escaped variable, and φs of two blocks stored in two blocks of a loop (M13). Each floor is a third of what the last run generated, with the count beside it in `internal/pair_mem_lean_shapes_test.go`.

# Result-zero after the address escapes

This section lists what the rule for a store after the address escapes relies on, and how each item is checked. It covers `flow.EscapedStoresRead` in `internal/flow/escape.go`, `readAfterEscape` in `internal/resultzero.go`, and `proof/Molint/ResultZeroEscape/`. The ids start with `ZE`. The status key and the way the links chain are the same as above, with `TestResultZeroEscapeAgreesWithLean` as the differential test. It generates about 4,500 functions in the shape `var r mo.Result[int]`, statements that take the address out, store, run code or branch, and a read. It reads each one's SSA into the model, and compares the verdict of the model with what `checkResultZero` reports at each store into `r`.

## What each theorem assumes

| id | statement | status | evidence |
| --- | --- | --- | --- |
| ZES1 | An instruction is one of seven kinds for the variable `r`: plain, a call that may run code, a use of `&r` that runs no code (hold), one that runs code (pass), a store, the allocation, or a direct read | Diff | `leanEscOp` classifies by a list of its own, not by calling the rule. A function with an instruction it does not know is skipped by kind, and any difference with the rule fails the test |
| ZES2 | `Preds` and `Succs` list the same edges, as many times each | Diff | `leanEscEdges` fails the test on a block where they differ |
| ZES3 | A store puts the zero `Result` when its value is the zero constant. A call's result and a copy of `r` do not | Diff | `leanEscStored` skips any other value, "a stored value of kind". The tracer's judgement of an arbitrary value is the subject of the result-zero value model, not of this slice |
| ZES4 | The function has one variable named `r` whose address is taken. A variable with no address taken is lifted by SSA and has no escape | Diff | `leanEscReadFunc` skips "N allocations of r: its address is not taken". About 7% of the generated functions |
| ZES5 | A load that only feeds stores back into `r` is not a read, and its store-back is a store of a value that is not the zero | Diff | `leanEscOnlyFeedsStores` reads it as the rule's `escapeSelfCopy` does. The `copyBack` statement and the deferred named results generate it, and the analyzer agrees with the model on all of them. It is an accepted miss (ZEG2) |
| ZES6 | The recover block of a function with a `defer` has no predecessor and is left out. Block 0 starts at the allocation, since nothing before it can touch `r` | Diff | The named results with deferred literals are compared. A recover block that is a predecessor fails the test |
| ZES7 | Code that runs once the address is out may write `r`, with the zero, with another value, or not at all. Where the address went is not known | Out of scope | A premise of the rule, written in `Run.lean` as `Exec`. Each rejected design in `design/implementation.md` is a counterexample to the opposite premise |
| ZES8 | `Prog.wf`: the entry exists and has no predecessor, every predecessor is a block, and every block is reached from the entry | Lean + diff | Decidable. The test asks the model for it on every program. Every generated function is well-formed, a variable declared in a loop too: an allocation may be anywhere, and makes the variable again (ZEG1) |
| ZES9 | The walk of `storesUntil` finds the stores that a search of the graph by rounds finds, and `escapeBefore` the blocks that a search finds | Lean | `Prog.search_sound`, `Prog.search_complete`, `Prog.hits_iff`, `Prog.escapeBefore_iff` |
| ZES10 | The rule reports at the position of the store, and nowhere else once the address has escaped | Diff | The test compares each store into `r`, and fails on a report inside a function with an escape that is not at one |

## What is proved

| id | statement | status | evidence |
| --- | --- | --- | --- |
| ZEP1 | **Soundness.** On a program that passes `Prog.wf`, a report means a run reaches a read of `r` after the store, the address was out when the store ran, no code ran since, and `r` holds the stored zero, whatever the holder does | Lean | `Prog.reports_sound` |
| ZEP2 | **Completeness.** A run that reads the stored zero, with the address out when the store ran and no code since, is reported, on any run and whatever the holder does. It needs only that predecessors are blocks | Lean | `Prog.reports_complete` |
| ZEP3 | A report is exactly such a run | Lean | `Prog.reports_iff` |
| ZEP4 | **Interruption means no report.** A store that every walk to a read leaves through an instruction that stops, or that no read sees, is not reported | Lean | `Prog.no_report_when_interrupted`, `Prog.no_report_when_no_clean_read` |
| ZEP5 | A program with no instruction that uses the address reports nothing | Lean | `Prog.silent_without_escape` |
| ZEP6 | Each row of "After the address escapes" in `design/rules.md` is a program, and the model reports it as the table says | Lean | `sinkThenZero_reported`, `zeroThenArithmetic_reported`, `initThenDecode_silent`, `zeroThenHold_silent`, `heldThenCall_silent`, `zeroThenOverwrite_silent`, `onePathIsEnough_reported`, `escapeOnOnePath_reported`, `resetInLoop_silent`, `deferRewrites_silent`, `twoZeroes_reported`, `declaredInLoop_silent`, `holdThenZeroInLoop_reported` |
| ZEP7 | Reporting every zero stored into an escaped variable is unsound | Lean | `every_escaped_store_unsound` |
| ZEP8 | Stopping only at a call that takes `&r` is unsound, and a holder can erase the zero | Lean | `only_addr_calls_stop_unsound`, `heldThenCall_erased` |
| ZEP9 | Reporting only when every path from the store is clean is incomplete | Lean | `every_path_clean_incomplete` |
| ZEP10 | The Lean port is the Go rule, on about 4,200 compared functions, and the design's answer for the first store of each hand-written shape is the analyzer's | Diff | `TestResultZeroEscapeAgreesWithLean`, with a floor for each statement kind and each shape. `scripts/controls.sh` seeds sixteen bugs in the Go code, nine in the port and six in the proofs |

## Gaps

| id | statement | status | evidence |
| --- | --- | --- | --- |
| ZEG1 | When `r` is declared inside a loop, `for { var r mo.Result[int]; r = zero; holder.p = &r; use(r) }` was reported at the store ([#62](https://github.com/mpyw/molint/issues/62)), though `design/rules.md` lists "the store comes before the escape" as not reported. `escapeBefore` took the escape that the loop brings back, which is the address of the variable of the round before | Lean + diff | Fixed. `escapeBefore` takes no escape that an allocation of `r` comes after, on the way to the store: the variable of the store is a new one. `anyRound_unsound` proves the former rule reports the program with no run, `declaredInLoop_silent` that the rule does not, and `holdThenZeroInLoop_reported` that an escape in the same round is still reported. The proofs hold on any placement of the allocation. The test generates the family and holds the analyzer to the model on it, with a floor for reported and silent stores. The fixtures `ZeroThenHoldInLoop` and `HoldThenZeroInLoop` hold the analyzer too. An escape may also come before the allocation in its own block. In a loop with no condition, or a goto back over the declaration, go/ssa puts a φ that takes `&r` of the round before at the top of the block that makes `r`. `escapeBefore` checks for the allocation after the escape in that block too, both for a store in the block and for the walk to other blocks. The fixtures `Bare`, `GotoLoop` and `BareStoreInBranch` hold the analyzer, and the generator writes a loop with no condition, with a floor for each of the two checks |
| ZEG2 | `x := r; r = x; use(r)` after the address escaped is not reported, since the copy only feeds the store back. The zero is still what the read sees | Diff | The `copyBack` statement. The analyzer and the model both stay silent. A report would need the rule to follow the copy |
| ZEG3 | A function literal that loads `r` reads it later, when it runs. That read is not one of the function's | Out of scope | `loadClosure`: the model takes the making of the closure as plain, as the rule does |
| ZEG4 | A store of a value that is not the zero constant, such as a parameter or a φ of two values, may still be the zero | Out of scope | The stored value is the flag of the store (ZES3). The tracer's judgement is the subject of the result-zero value model |
| ZEG5 | `go/ssa` builds the graph and the instructions as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |

# Local store: the loads of a variable SSA does not lift

This section lists what the rule for the load of one variable that SSA does not lift relies on, and how each item is checked. It covers `Tracer.Is` on a load, `Tracer.load` and `Tracer.followed` in `internal/flow/tracer.go`, `storesReaching` in `internal/flow/store.go`, and `proof/Molint/LocalStore/`. The ids start with `LS`. The status key and the way the links chain are the same as above, with `TestLocalStoreAgreesWithLean` as the differential test. It generates about 20,000 functions of a variable `p` in memory (a named result with a `defer`, or a local that a function literal captures), any mix of branches, loops, stores, literals that hold `p`, and a bare return or `return p`. It reads each load's SSA into the model, and compares the verdict of the model with what the analyzer reports at that return. A `return` with operands that stores a value is judged on the value (family R), not as a load.

## What each theorem assumes

| id | statement | status | evidence |
| --- | --- | --- | --- |
| LSS1 | The function has one variable `p` in memory. Its events are the `Alloc` (a store of the nil constant), stores of an operand with the check that dominates the store, and code that holds the address (a deferred literal at the `RunDefers`, a literal that is called, a call that takes `&p`) | Diff | `leanLSReadFunc` reads them from the SSA, and skips "two variables named p", "a go statement" and "no return loads p". Nothing was skipped in the last run |
| LSS2 | A stored operand is the nil constant, an `&T{}`, or a call result or parameter. A φ, a conversion or a load as an operand is outside | Diff | `leanLSOperand` skips "a stored value of kind". A store back of a load of `p` is one of them, and the analyzer recurses without end on a loop that does it (M11) |
| LSS3 | The escape is what the referrers of the `Alloc` say: a function literal that only loads it, one that stores into it, or an address passed on | Diff | `leanLSEscapeOf` reads it by code of its own, not by `Tracer.followed`, so the analyzer's idea of a followed variable is held to a second reading |
| LSS4 | The effect of code that holds the address is `keeps`, or a store of nil, `&T{}` or a value from outside. It is read from the literal's first store, and a call that takes `&p` is a store of a value from outside | Diff | `leanLSHolders`. A followed variable is held by code that keeps it, which `Prog.wf` asks (`holds`) |
| LSS5 | The recover block of a function with a `defer` has no predecessor and is left out | Diff | `leanLSReachable`. An edge from such a block fails the test |
| LSS6 | Branches and loops are taken as independent, so each path of the graph is a run | Out of scope | The premise of `design/rules.md` ("Gaps"). LSG1 is its consequence |
| LSS7 | `Prog.wf`: the entry exists and nothing enters it, every edge comes from a block, every block is reached, the load is at a gap of a block, a followed variable is held by code that keeps it, and no check is dead (an `&T{}` checked nil, the nil constant checked not nil) | Lean + diff | Decidable. The test asks the model for it on every program and for the clause that fails. The generator makes dead checks on purpose: 650 programs, none of them used by a theorem. Each clause is needed: LSP8 |
| LSS8 | The walk of `storesReaching` finds the stores that a search over the graph by predecessors finds, and a block is entered at most once | Lean | `Prog.mem_storesReaching`, with `Prog.storesWalk_sound` and `Prog.storesWalk_complete`. `Prog.n + 1` rounds are enough |

## What is proved

| id | statement | status | evidence |
| --- | --- | --- | --- |
| LSP1 | **Soundness.** On a program that passes `Prog.wf`, a report means some run loads the nil constant, or a value from outside that passed a nil check, whatever the loops | Lean | `Prog.reports_sound`. A run is a path of the graph that executes the events in order (`Run.lean`), and does not read the rule |
| LSP2 | **Completeness.** For a followed variable, every run that loads such a value is reported | Lean | `Prog.reports_complete`, `Prog.reports_iff` |
| LSP3 | A variable that is not followed is never reported | Lean | `Prog.silent_unfollowed`. Its miss is LSG2 |
| LSP4 | A report has a cause: the `Alloc`, or a store of the nil constant, or a store of a value checked nil. A program with no such store is silent, and so is a value from outside or an `&T{}` that is not checked nil | Lean | `Prog.reports_cause`, `Prog.silent_no_nil_source`, `Prog.silent_outside_unchecked`, `Prog.silent_built_unchecked` |
| LSP5 | A store before the load in its own block kills every store before it, and the rule is what a search over the graph says, with no walk and no fuel | Lean | `Prog.reports_of_local_store`, `Prog.reports_iff_reaches` |
| LSP6 | Following a variable whose address escapes is unsound: `p = nil; defer func() { p = def }(); return` is reported and no run loads nil | Lean | `escape_unsound`, `deferred_store_not_followed`. The rejected rule is `local_store_escape` |
| LSP7 | Reading the last store in the text is incomplete: `if a { p = nil } else if b { p = &T{} } else { p = &T{} }; return` loads nil on the first arm, and so does an arm that keeps the `Alloc` | Lean | `last_store_incomplete`, `last_keep_incomplete`. The rejected rule is `local_store_last` |
| LSP8 | Each clause of `Prog.wf` that costs something is needed: a dead check on an `&T{}` is reported and no run passes it, a block that no edge enters is reported, and a literal that stores into a followed variable is both reported with no run and missed | Lean | `dead_check_unsound`, `unreachable_unsound`, `holds_unsound`, `holds_incomplete` |
| LSP9 | A literal that only loads the variable keeps it followed. Arms that each store `&T{}` kill the `Alloc`'s nil, and the same arms in a loop that may run no round do not. A store before the load kills the nil that reaches its block | Lean | `load_only_capture_followed`, `arms_kill_entry`, `loop_lets_entry_reach`, `overwrite_before_load` |
| LSP10 | The Lean port is the Go rule, on about 23,800 compared returns with none skipped, and a floor for each shape | Diff | `TestLocalStoreAgreesWithLean`: no escape, a literal that loads, one that stores, an address passed on, with a loop and without, a nil from an arm, a store before the load, a value from outside checked nil and not nil, a dead check, several returns of one function. `scripts/controls.sh` seeds seven bugs in the Go code, eight in the port and six in the proofs |

## Gaps

| id | statement | status | evidence |
| --- | --- | --- | --- |
| LSG1 | A check on an earlier load of the variable is not carried to later loads: `if p == nil { p = def }; return p` is reported through the `Alloc`'s zero, though the check replaced it. The same holds for a comparison with the zero `Result` | Out of scope | `design/rules.md` lists it in "Gaps". It is the correlated branch of LSS6. The model has no load as an operand |
| LSG2 | A variable whose address escapes is not followed, so a run can load nil there with no report: `p = &T{}; defer func() { p = nil }(); return` | Lean | `escaped_nil_missed`. The price of LSP6, and the rule's choice |
| LSG3 | A `return` with operands is judged on the value it stores, not as a load: `defer func() { if p == nil { p = def } }(); return nil` is reported | Lean | Family R: `report_not_returned`, `nil_not_reported` |
| LSG4 | A store of a φ, a conversion or a load into `p` is not modelled | Out of scope | LSS2: the test skips such a function. The nil value model reads a φ, and the memory model reads a load as an operand. This one reads neither. A store back of a load of `p` in a loop is M11 |
| LSG5 | Several variables in memory are not modelled | Out of scope | The test skips "two variables named p". A second variable adds nothing a store does not already model |
| LSG6 | `go/ssa` builds the graph and the instructions as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |

## The oracle: the run semantics against real execution

The Lean run semantics (`Prog.Returns` and its relatives) is held to real Go execution of the generated functions, not only the rule to the analyzer. Each generated function is built with a record at each judged point, on the runtime `internal/leanmodel/rt`, and run on every choice of its calls that fits a budget (9, then 15, 21 and 27 for the functions that need more). The Lean model lists what a run can hand back on the same budget, and the test holds the two sets together. The oracle runs generated code only, and locally under `sandbox-exec -f ~/.claude/hooks/nonet.sb`.

| id | statement | status | evidence |
| --- | --- | --- | --- |
| OR1 | The search lists exactly the values the runs within a budget of calls give, when it was not cut | Lean | `NilValue.Prog.runs_iff`, `runs_iff_returns`; `Pairing.Prog.runs_iff`, `runs_iff_returns`; `Memory.Prog.runs_iff`, `runs_iff_returns`; `ReturnStore.Prog.mem_vals`; `LocalStore.Prog.runs_iff`, `runs_iff_returns`; `Oracle.walk_sound`, `Oracle.walk_complete`, `Oracle.runs_iff`, `Oracle.search_sound`, `Oracle.search_complete` |
| OR2 | What a real return hands back is in what the model lists, on the same budget | Diff | `TestNilValueMatchesRuns`, `TestResultZeroMatchesRuns`, `TestPairingMatchesRuns`, `TestMemoryPairingMatchesRuns`, `TestReturnStoreMatchesRuns`, `TestLocalStoreMatchesRuns` |
| OR3 | A function that branches on nothing but a choice has exactly the runs the model lists | Diff | the same tests, "no other branch" shapes. The return store has no branch at all, so every function is held to equality |
| OR4 | A run that hands back the zero value from constants is a return the analyzer reports, and with no other branch the analyzer reports exactly those | Diff | the pairing, nil value, result-zero and memory tests, after the larger budgets |
| OR5 | A variable that is in memory and not followed (a literal writes it, or its address is passed on) reads as a value from outside in the model, so there only OR2 for the pair is held, and the analyzer is silent by design | Diff, stated gap | `TestMemoryPairingMatchesRuns`, shape "a value the model does not follow". The tests of the nil value, result-zero and pairing rules have no such value |
| OR6 | The return store: with no deferred literal that writes the result, the analyzer reports the return exactly when some real run returns the nil constant. With one, the verdict is the stored value's and the run is the literal's, and the two differ in both directions | Diff | `TestReturnStoreMatchesRuns` (63 functions: every operand and every list of up to two literals) |
| OR7 | A report with no real run within 27 calls is a program that fails `Prog.wf`, where the soundness theorem does not apply. 2 pairing and 12 memory functions are such, and none passes `Prog.wf` | Diff | `leanOracleFamily.excused`, `maxUndecided: 0` |

The values the recorder reads. A return records what it stores or loads, before the deferred calls run, except in the return store, where the recorder is the first deferred call of the function and runs last, since the judged value is the one the caller gets. For a variable that the rule follows a deferred literal only loads it, so the two are the same. A run is clean when it took no bad value from outside, so a bad result in it came from a constant.

### The oracle of the local store rule

| id | statement | status | evidence |
| --- | --- | --- | --- |
| LSO1 | The listing of `Prog.runs` is exactly the values the runs within a budget of calls read at the judged load, when the search was not cut | Lean | `LocalStore.Prog.runs_iff` |
| LSO2 | Some run within the budget loads a nil value that the rule reports exactly when the listing holds one, and a listed one on a followed variable is a report | Lean | `LocalStore.Prog.runs_iff_returns`, `Prog.reports_of_runs` |
| LSO3 | What a real load hands back, after the deferred calls of a named result ran, is in what the model lists | Diff | `TestLocalStoreMatchesRuns`. Where a literal stores into the variable on a condition, only the values of any run are compared (the extractor reads the literal as an unconditional store, and the oracle asks with a store from outside) |
| LSO4 | A function that branches on nothing but `cond()` has exactly the runs the model lists, for a variable that is followed or not | Diff | the same test, "no other branch" shapes |
| LSO5 | A run of a followed variable that hands back nil from constants is a load the analyzer reports. For a variable that is not followed the analyzer is silent by design, and nothing is claimed | Diff | the same test; shapes "followed ..." and "not followed ..." |
| LSO6 | The generated `keep(&p)` stores a value from outside and counts one choice, as the model reads a call that takes the address (`setsOut`) | Diff | the header of `oracle_localstore_lean_test.go`, control "the generated program's keep does not store" |

### The oracle of `result-zero` after the address escapes

The oracle runs a rewrite of each generated function, P*, that has the lines of the function the analyzer reads, P. Every branch is a free choice, and every call that the model reads as code that runs is a call of a holder that, once the address is out, may leave `r`, write the zero, or write another value. A read goes through `rt.Seen`, which records the value it really got and the harness's own `src`, `srcOut` and `quiet` of the model's state. A choice counts against the budget (9, then 12, 15 and 19 for the functions that need more): a branch, a call, a use of `&r`. The model charges the same slots (`cost b i`, read from the SSA).

| id | statement | status | evidence |
| --- | --- | --- | --- |
| RZO1 | The listing of `Prog.runs` is exactly the states of `r` that the runs within a budget see at a read, when the search was not cut | Lean | `ResultZeroEscape.Prog.runs_iff`, `reachable_iff`, `mem_exec`, `mem_nexts` |
| RZO2 | The state that the rule reports (`St.reads`) is listed at some read exactly when some run within the budget reads it, and a listed one is a report | Lean | `ResultZeroEscape.Prog.runs_iff_returns`, `Prog.reports_of_runs` |
| RZO3 | What the real runs see at each read is exactly what the model lists. Every branch of P* is a free choice, so no state of the model is out of reach of a run | Diff | `TestResultZeroEscapeMatchesRuns`, and the fixed programs, whose reads are worked out by hand |
| RZO4 | A run that reads the zero of a store, with the address out when the store ran and no code since, is a store the analyzer reports. A store the analyzer reports in a program that passes `Prog.wf` is read so by some run, on a budget up to 19 | Diff | the same test (`leanOracleEscMaxUndecided: 0`) |
| RZO5 | A branch whose two arms meet at once has no slot in the model, so P writes `n++` in the arm of a `continue`, and a `select` is a call with no branch. A rewrite that kept the branch would count a choice that the model has not | Diff | the generator, `render` of `continue`; the budget comparison of every function |
| RZO6 | After a closure that only loads, the address is where it was: P* does not replace `holder.f` there. The model's "once out, always out" is the hypothesis, and P* keeps the holder as the model has it | Diff, stated gap | `leanEscStarSteps`, "loadClosure" |
| RZO7 | Not run: a function with a `defer` (a deferred call runs at the return, and the model puts it at the statement), and a function that stores `r` into itself (`copyBack`, or a return of `r` in a function with a named result): the model reads that store as a store of another value on purpose, and a real self-copy keeps what `r` holds | Stated gap | the share of each is logged by the test. `TestResultZeroEscapeAgreesWithLean` still holds the rule to the model on them |
