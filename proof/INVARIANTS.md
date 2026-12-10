# Invariants

This file lists what the pairing rule of `return-nil` relies on, and how each item is checked. It covers `internal/flow/pair.go`, `internal/flow/store.go`, `proof/Molint/Pairing/` (families S, P, G) and `proof/Molint/Memory/` (family M). A later slice adds its own families after these. The former FSL claim that every run returning the pair is reported (G2) is now P10.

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
| S6 | `Prog.wf`: every block is reached from the entry, every φ operand names a φ that some run visits first, the two results are φs of one block, no check is dead | Lean + diff | `Prog.wf` is decidable. The test asks the model for it on every program. Soundness needs every clause. Completeness reads the coherence and placement clauses, and not the other two. `incoherent_unsound` and `incoherent_incomplete` show the coherence clause is needed for both. `dead_check_unsound` shows the dead-check clause is needed for soundness |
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
| G1 | Two φs of different blocks are reported although no run returns the pair | Lean + diff | `incoherent_unsound` proves it. The test holds the analyzer to it with `Mismatched`, and a floor. The Go code is not fixed |
| G3 | Branches are independent: a check on one value says nothing of another (`ASSUME-1`) | Out of scope | The former spec `nil_value_correlated.fsl` was the gap. The run model applies a check only to the value it is about |
| G4 | Loads and stores of a variable that SSA does not lift (a defer, a closure, an address taken) | Diff | Family M models one pointer variable and one second-result variable. The rejected rules `pairing_load_whole` and `pairing_bare_return` are theorems (M3). That the rule is exact where it should be is tested, not proved (M5, M6). Two variables of one type, and the stores of `local_store*` and `return_store_deferred`, are not modelled yet (roadmap #53) |
| G5 | `go/ssa` builds the graph and the φs as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |
| G6 | A check on a value that an edge carries, and that is no φ operand, is read by the analyzer and not by the model | Open | 28 of the skipped programs disagree with the model when the skip is lifted. The smallest is `u := f(); s := h(); if u != nil { s = true } else { s = true }; return u, s`: the analyzer reports the else edge, where `u` is nil, and the model has no check there. Widening the model to carried values would close it |

## Family M: loads and stores of a variable SSA does not lift

The model is `proof/Molint/Memory/`. It extends the program with one pointer variable and one second-result variable, each kept in memory or lifted, and the events on them: the `Alloc` as a store of the zero value, stores with the check at the store, and loads, which are operands. A load reads the last store before it in the run's trace (`Prog.evalP`, `Prog.evalS`), apart from the rule. `TestMemoryPairingAgreesWithLean` generates functions with a named result and a `defer`, or a captured local, reads each return from real SSA, and compares three things: the analyzer with the Lean port, `Prog.wfParts` with a second computation in Go, and, on a program that passes `Prog.wf`, the port with a bounded search over runs.

| id | statement | status | evidence |
| --- | --- | --- | --- |
| M1 | The model reads each generated function the way go/ssa builds it: one `Alloc` per variable in the entry block, loads as operands, and the stores and loads of a return's epilogue (the copy of the results into a function with a `defer`) are not events | Diff | `leanMemFn` and `epilogue`. A program that breaks it fails the `shape`, `placed` or `alloc` clause, which the test requires of every program it compares |
| M2 | The Lean port is the Go rule for the stores: `pairStep`, `pairStoresOnEdge`, `pairFollowedLoad`, `pairStores`, `pairLoadBefore`, `pairStoresFrom` | Diff | The analyzer's verdict equals the port's on every program compared, 19,173 of 21,832 in the last run. `scripts/controls.sh` seeds nine bugs in the Go code and seven in the port |
| M3 | A load judged whole beside a φ is unsound, a load read along the edge only in the φ's own block is unsound, each load of a bare return judged on its own is unsound, and a rule that counts every store ever made is unsound. They replace the specs `pairing_load_whole`, `pairing_bare_return` and `result_zero_nokill` | Lean | `load_whole_unsound`, `later_block_unsound`, `bare_each_unsound`, `nokill_unsound` |
| M4 | Each guard of the walks is needed. The earlier load does not see a store after it (`passed`): a rule that reads both variables at the later load misses a run. The load that comes first on every path is not walked as the later one (`pairLoadBefore`): walking it reports a pair no run returns, in a loop. A load is read along the edge only where the φ's block dominates it (`pairStep`): reading it along the edge misses a run, in a loop | Lean | `earlier_load_incomplete`, `loop_loads_unsound`, `loop_load_incomplete`. The guard that walks both orders when neither load comes first is needed only on a program with a load as an operand, which `Prog.wf` leaves out (`loadOperand`), so the differential test holds it (floor "neither dominates") |
| M5 | **Soundness.** On a program that passes `Memory.Prog.wf`, a report means some run returns the pair | Diff | Not proved. The test finds, for each reported program that passes `wf`, a run of at most 14 visits, or 30 when the first search misses. 2,720 reported programs, no difference. Needs: the last store before a load on some run is a store the rule's walk finds (dominance, and the last visit of a block), and a loop surgery to cut a run at a repeat |
| M6 | **Completeness.** On a program that passes `Memory.Prog.wf`, a run that returns the pair is reported | Diff | Not proved. The search finds no run that the rule misses, on 9,221 silent programs that pass `wf`. Needs the same lemmas, the other way |
| M7 | Each clause of `Memory.Prog.wf` that costs something is needed: a dead `u == nil` on a load, a load as a φ or store operand, a φ operand that comes after a store on a branch | Lean | `load_check_unsound`, `load_operand_unsound`, `restore_unsound`, `phi_after_store_unsound`. A loop with a store and a φ is a case of the last, found by the test and not a theorem, since a loop needs a proof by invariant |
| M8 | A pointer or second result that is a load of a variable that is not followed is never reported, and a second result stored only good values and values from outside is never reported | Lean | `silent_unfollowed_pointer`, `silent_unfollowed_second`, `silent_quiet_second` |
| M9 | `shape`, `placed` and `alloc` hold of what go/ssa builds. `coherent`, `deadCheck`, `loadOperand` and `phiAfterStore` say what the rule is exact on, and the Lean answer for them is the Go answer | Diff | `leanMemClauses` fails the test when `Prog.wfParts` and the second computation in Go differ on any program, and when `shape`, `placed` or `alloc` is false |
| M10 | The extractor reads only a function of one pointer variable and one second-result variable in memory, with at most one φ of each in a block | Diff | The test skips the rest by name and counts it: 12% of the generated programs, with a limit of 40% |
| M11 | `Tracer.Is` and `Tracer.load` recurse without end on a variable that a loop stores a load of: `u = &T{}; for cond() { x := u; u = x }; return` in a function with a `defer` and a named result. The analyzer overflows its stack | Open | Found by the generator and not fixed here (`internal/flow/tracer.go:84` calls `load`, `tracer.go:132` calls `Is`, with no visiting set). The generator writes a store of a temporary only outside a loop, so that the test does not crash. A fix needs a visiting set for loads, as `Tracer.phi` has for φs |

Shapes that the test holds a floor for: stores in loops, an `if` before and after a load, a load in a later block than a φ, the second result loaded early and stored after (and the pointer), both loads dominating or neither, and an escaped variable. Each floor is a third of what the last run generated, with the count beside it in `internal/pair_mem_lean_shapes_test.go`.
