# Invariants

This file lists what the pairing rule of `return-nil` relies on, and how each item is checked. It covers `internal/flow/pair.go` and `proof/Molint/Pairing/`. A later slice adds its own families after these. The former FSL claim that every run returning the pair is reported (G2) is now P10.

## Status key

| Status | Meaning |
| --- | --- |
| Lean | A theorem in `proof/Molint/Pairing` states it |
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
| G4 | Loads and stores of a variable that SSA does not lift (a defer, a closure, an address taken) | Out of scope | The former specs `pairing_load`, `pairing_load_whole`, `pairing_stores` and `pairing_bare_return` covered it. Not proved yet (roadmap #53); a later slice |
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

