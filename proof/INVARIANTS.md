# Invariants

This file lists what the pairing rule of `return-nil` relies on, and how each item is checked. It covers `internal/flow/pair.go` and `proof/Molint/Pairing/`. A later slice adds its own families after these.

## Status key

| Status | Meaning |
| --- | --- |
| Lean | A theorem in `proof/Molint/Pairing` states it |
| Lean + diff | A theorem states it, and `TestPairingAgreesWithLean` holds the Go code to the Lean port on generated functions |
| Diff | Only the differential test checks it: the extractor reads each generated function's real SSA and skips or fails what is outside the model |
| Out of scope | Not checked here, for the reason given |
| Open | Nothing checks it. The row says what would |

## How the links chain

1. **Lean proves the rule.** `Prog.reports_sound` says a report means some run returns the nil pointer with the bad second result. `proof/verify.sh` builds every file and fails when a theorem rests on an axiom beyond Lean's standard three.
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
| S6 | `Prog.wf`: every block is reached from the entry, every φ operand names a φ that some run visits first, the two results are φs of one block, no check is dead | Lean + diff | `Prog.wf` is decidable. The test asks the model for it on every program. `incoherent_unsound` and `dead_check_unsound` show that two of its clauses are needed |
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
| P9 | The Lean port is the Go rule | Diff | `TestPairingAgreesWithLean` compares the verdict for each return. `scripts/controls.sh` seeds six bugs in the port and ten in the Go code |

## Gaps

| id | statement | status | evidence |
| --- | --- | --- | --- |
| G1 | Two φs of different blocks are reported although no run returns the pair | Lean + diff | `incoherent_unsound` proves it. The test holds the analyzer to it with `Mismatched`, and a floor. The Go code is not fixed |
| G2 | A report is complete: every run that returns the pair is reported | Open | The former FSL spec `pairing.fsl` said it for one shape. The Lean model has no theorem yet (roadmap #53). It would need the `seen` set shown equal to reachability |
| G3 | Branches are independent: a check on one value says nothing of another (`ASSUME-1`) | Out of scope | The former spec `nil_value_correlated.fsl` was the gap. The run model applies a check only to the value it is about |
| G4 | Loads and stores of a variable that SSA does not lift (a defer, a closure, an address taken) | Out of scope | The former specs `pairing_load`, `pairing_load_whole`, `pairing_stores` and `pairing_bare_return` covered it. Not proved yet (roadmap #53); a later slice |
| G5 | `go/ssa` builds the graph and the φs as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |
| G6 | A check on a value that an edge carries, and that is no φ operand, is read by the analyzer and not by the model | Open | 28 of the skipped programs disagree with the model when the skip is lifted. The smallest is `u := f(); s := h(); if u != nil { s = true } else { s = true }; return u, s`: the analyzer reports the else edge, where `u` is nil, and the model has no check there. Widening the model to carried values would close it |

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
| ZES8 | `Prog.wf`: the entry exists and has no predecessor, every predecessor is a block, the allocation is the first instruction of the entry and the only one, and every block is reached from the entry | Lean + diff | Decidable. The test asks the model for it on every program. The generated functions are well-formed, except the family of a variable declared in a loop, which must not be. The allocation clause is needed: ZEG1 |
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
| ZEP6 | Each row of "After the address escapes" in `design/rules.md` is a program, and the model reports it as the table says | Lean | `sinkThenZero_reported`, `zeroThenArithmetic_reported`, `initThenDecode_silent`, `zeroThenHold_silent`, `heldThenCall_silent`, `zeroThenOverwrite_silent`, `onePathIsEnough_reported`, `escapeOnOnePath_reported`, `resetInLoop_silent`, `deferRewrites_silent`, `twoZeroes_reported` |
| ZEP7 | Reporting every zero stored into an escaped variable is unsound | Lean | `every_escaped_store_unsound` |
| ZEP8 | Stopping only at a call that takes `&r` is unsound, and a holder can erase the zero | Lean | `only_addr_calls_stop_unsound`, `heldThenCall_erased` |
| ZEP9 | Reporting only when every path from the store is clean is incomplete | Lean | `every_path_clean_incomplete` |
| ZEP10 | The Lean port is the Go rule, on about 4,200 compared functions, and the design's answer for the first store of each hand-written shape is the analyzer's | Diff | `TestResultZeroEscapeAgreesWithLean`, with a floor for each statement kind and each shape. `scripts/controls.sh` seeds fifteen bugs in the Go code, nine in the port and six in the proofs |

## Gaps

| id | statement | status | evidence |
| --- | --- | --- | --- |
| ZEG1 | When `r` is declared inside a loop, `for { var r mo.Result[int]; r = zero; holder.p = &r; use(r) }` is reported at the store, though `design/rules.md` lists "the store comes before the escape" as not reported. `escapeBefore` takes the escape that the loop brings back, which is the address of the variable of the round before. No run reads the store with the address out. The zero is the value the read sees, so nothing wrong is reported, but the row is not what the rule does | Lean + diff | `declaredInLoop_reported`, `declaredInLoop_not_wf`, `declaredInLoop_needs_wf` prove it. The test generates the family, 193 functions, and holds the analyzer to the model on them. The Go code is not fixed |
| ZEG2 | `x := r; r = x; use(r)` after the address escaped is not reported, since the copy only feeds the store back. The zero is still what the read sees | Diff | The `copyBack` statement. The analyzer and the model both stay silent. A report would need the rule to follow the copy |
| ZEG3 | A function literal that loads `r` reads it later, when it runs. That read is not one of the function's | Out of scope | `loadClosure`: the model takes the making of the closure as plain, as the rule does |
| ZEG4 | A store of a value that is not the zero constant, such as a parameter or a φ of two values, may still be the zero | Out of scope | The stored value is the flag of the store (ZES3). The tracer's judgement is the subject of the result-zero value model |
| ZEG5 | `go/ssa` builds the graph and the instructions as the model reads them | Out of scope | The builder is not proved (roadmap #53). The extractor reads its output on every generated program |
