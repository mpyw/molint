---
name: lean-proofs
description: "Write or change the Lean proofs in molint's proof/ directory, or port a Go rule to Lean. Read before adding a theorem, changing a definition that Main.lean exposes, changing internal/flow/pair.go, reviewing a PR that changes proof/, or answering whether the proofs are enough."
---

# Proofs that carry weight

`proof/verify.sh` checks the mechanics: every file is imported and built, no escape hatch such as `sorry`, `axiom`, `native_decide`, or `implemented_by` is used, and every theorem rests on the standard axioms only. This skill covers what no script can judge, which is whether a theorem says anything.

## What is proved, and what is not

The slice in `proof/Molint/Pairing/` is the pairing rule of `return-nil` (`flow.Pair` in `internal/flow/pair.go`, specified in `design/rules.md`).

| File | Holds |
| --- | --- |
| `Model.lean` | The program: blocks, edges, φ-nodes, per-edge checks. `Prog.wf`, the decidable check that every theorem assumes |
| `Rule.lean` | The port of `pair`, `pairSettle`, `pairStep`. `Prog.reports` |
| `Run.lean` | What a run of the function is and what it returns, without the rule's help |
| `Graph.lean` | Facts about `Prog.wf`, and how to build a run |
| `Sound.lean` | `pairGo_sound`: a report holds at every depth. `Prog.reports_sound`: the soundness theorem |
| `Complete.lean` | `reaches_of_run`: a run is a chain of the rule's steps. `pairGo_search`: a search that returns `false` leaves a closed set, and the fuel is never used up. `Prog.reports_complete`, `Prog.reports_iff` |
| `Silent.lean` | The theorems that say what the rule never reports |
| `Counter.lean` | A program for each guard and each rejected rule |

`proof/INVARIANTS.md` lists each hypothesis and which check covers it.

The rule reads SSA, which `go/ssa` builds. This project does not prove the builder. The model states what it assumes of the builder in `Model.lean`'s header, and `internal/pair_lean_test.go` reads each generated function's real SSA into the model, so the assumptions are held to the real SSA on every generated program.

The loads and stores of a variable SSA does not lift (a result of a function with a `defer`, a local that a function literal captures) are in `proof/Molint/Memory/`, which extends the model of the pairing rule with one pointer variable and one second-result variable. It is proved in part. The rest is checked by the differential test only, and `proof/INVARIANTS.md` says which is which (family M).

| File | Holds |
| --- | --- |
| `Memory/Model.lean` | Events on a variable (`Alloc` as a store of the zero, stores with a check, loads as operands), the graph and its dominance. Holds no rule, so a later slice can reuse it |
| `Memory/Run.lean` | A run's trace, and what a load reads: the last store before it in the trace, apart from the rule |
| `Memory/Rule.lean` | The port of `pairStep`, `pairStoresOnEdge`, `pairFollowedLoad`, `pairStores`, `pairLoadBefore`, `pairStoresFrom`, and the whole judgement of a load (`Tracer.Is`, `Tracer.load`). Each definition cites its Go line |
| `Memory/Wf.lean` | `Prog.wf`, as named clauses (`Prog.wfParts`). Three clauses state what go/ssa builds, and four state the class the rule is exact on |
| `Memory/Brute.lean`, `Memory/Search.lean` | A bounded search over runs, and its proof: a run found is a run (`search_sound`), and a search of a ranked program that finds none proves there is none (`no_run_of_search`), so a counterexample is `decide` |
| `Memory/Counter.lean` | A program for each rejected rule (`load_whole_unsound`, `later_block_unsound`, `bare_each_unsound`, `nokill_unsound`), the guard of `passed` (`earlier_load_incomplete`) and each clause of `Prog.wf` that costs something |
| `Memory/CounterLoop.lean` | The guards that only a loop shows (`loop_loads_unsound`, `loop_load_incomplete`). A loop cannot be searched to its end, so a run is shown by `search_sound` and the absence of one by following the shape of a run |
| `Memory/Silent.lean` | A pointer or second result that is a load of a variable that is not followed is never reported, and a variable that only good values and values from outside are stored into is never reported |
| `Memory/Json.lean` | What `Main.lean` answers for a memory program |

Not proved: that the rule is sound and complete on a program that passes `Memory.Prog.wf`. The differential test compares the verdict with a search over runs on every generated program, and finds no difference. The proof needs the dominance lemmas of the run semantics, and is the open work of the slice. Do not write that the memory rule is proved.

Not in the slice: the rules other than the pairing of `return-nil`. The roadmap issue #53 holds a table of the claims the removed FSL specs made and which of them a theorem covers. A claim with no theorem is checked by nothing but the fixtures.

## Prove both directions, and prove the search finds what exists

`Prog.reports_iff` says the rule reports exactly when some run returns the pair. Soundness follows the rule's steps into a run. Completeness goes the other way: `Reaches` is the rule's steps with no `seen` and no fuel, `reaches_of_run` reads them off a run, and `pairGo_complete` shows `pairGo` finds a chain. A depth-first search with a `seen` set is complete only when every pair it enters is left closed, so the proof shows what a search that returns `false` leaves behind (`pairGo_search`), and that `Prog.fuel` is never used up (`Prog.rem` counts the pairs not yet entered). Without that, a pruned or truncated search would pass for complete.

## Do not hide the risk in a hypothesis

A theorem is only as good as its hypotheses. `Prog.wf` has three clauses that cost something:

* a φ of `u` and a φ of `s` meet at one block;
* no `u == nil` check is on `&T{}`;
* a φ operand names a φ that some run visits first.

Each has a counterexample in `Counter.lean`: `incoherent_unsound` found a real false positive in `pair`, `incoherent_incomplete` shows the same clause is needed for completeness, `dead_check_unsound` is the accepted gap of the dead check. When a hypothesis states something about the Go code, prove it in a theorem of its own, or make sure the differential test covers it, and name the one that does in the doc comment.

`Memory.Prog.wf` has four such clauses (`coherent`, `deadCheck`, `loadOperand`, `phiAfterStore`). The last three came from the brute-force search: the differential test found a program that the rule reports and no run returns, and the clause is the least thing that removes every one. Each has a program in `Memory/Counter.lean`. A clause the search showed to be unneeded (a loop that has a φ) was dropped, not kept for safety.

## Pair a guard with its counterexample

When the rule has a guard, such as the recursion into an earlier block or pairing along one edge, also prove that the guard is needed, with a concrete program that the unguarded rule reports and that no run returns. `naive_unsound` and `nonrecursive_unsound` do this for the rules that `design/rules.md` rejects. A new guard gets its counterexample, and a new rule gets a theorem that says what it covers.

## State the strongest true statement

When a theorem as first stated is false, find the counterexample, prove the strongest true statement, and record the counterexample in the doc comment. Soundness first said "a report means some run returns the pair". It is false for φs of different blocks, and the real analyzer reports that program. The statement now has the coherence clause, and the counterexample is a theorem.

## Make well-formedness decidable, and check it where programs are made

A predicate that a generated program must meet is a risk when nothing checks it. `Prog.wf` is a `Bool`. The generator's reading of the real SSA is held to it: the Lean model answers `wf` for each program, and the test fails when the answer is false for a program the generator meant to be well-formed. A theorem may not assume what no check enforces.

## Model what the run does, apart from the rule

A theorem compares two definitions: what the rule reports, and what a run returns. `Run.lean` defines a run, a φ's value, and what a check does, without reading `Rule.lean`. A run built from the rule's own steps agrees with the rule by construction, so soundness proves nothing.

## Say what the rule is silent on

A case for "maybe" or "can't tell", such as a value from outside, must make the rule silent, and a theorem must say so (`Prog.silent_pointer_outside`, `Prog.silent_second_outside`). Without the theorem, a later change can report on a guess.

## Test both sides of every theorem

| Port | Compared with | Test |
| --- | --- | --- |
| The rule (`Rule.lean`) | `flow.Pair` | `TestPairingAgreesWithLean`, build tag `leanmodel`, through `proof/Main.lean` |
| The model of the SSA (`Model.lean`) | The SSA that `go/ssa` builds | The same test: it extracts the model from each generated function |
| The memory rule (`Memory/Rule.lean`) | `flow.Pair` over loads | `TestMemoryPairingAgreesWithLean`, through `Main.lean`'s `memory` |
| The memory model (`Memory/Model.lean`) | The SSA of a function with a `defer` or a closure | The same test. It also compares `Prog.wfParts` with a second computation in Go, and a program that passes `Prog.wf` with the search over runs |

The generator varies every input the rule branches on: the shape of the graph, loops, nest depth, each check, each constant, and operands from outside. It has a floor that fails the test when a shape is never generated. Without the floor, a branch no input reaches passes every run.

Seed a bug in `scripts/controls.sh` that each check must catch. A bug in `Rule.lean` that the proofs hold for, because they hold for any rule that passes `wf`, is caught only by the differential test. Don't change a ported definition to make a proof easier. Prove a lemma about it.

## When the Go code changes

If a PR changes `internal/flow/pair.go` or `internal/flow/store.go`, change `Rule.lean` (and `Memory/Rule.lean`) in the same PR, then rerun `./proof/verify.sh` and `go test -tags leanmodel ./internal`. A change that makes a theorem false is a bug in the change or in the theorem. Find which, and say so in the PR.

## What Lean can't reach

Lean proves facts about the model. Whether the model matches the code is settled by the differential test. Whether the model of SSA matches `go/ssa` is settled by the extractor on generated programs, and no further. When someone asks whether the proofs are enough, answer for each link, and say which link covers each claim.

## Running it

```sh
cd proof && lake build                      # the proofs and molintmodel
./proof/verify.sh                           # the escape scan, the build, the axioms
MOLINT_LEAN_MODEL=$PWD/proof/.lake/build/bin/molintmodel go test -tags leanmodel ./internal
./scripts/controls.sh                       # each seeded bug must be caught
```

`lean-toolchain` pins the Lean version, which elan installs on first use. A new theorem needs a line in `proof/Axioms.lean`: `verify.sh` fails until `./proof/theorems.sh` is run into it, after `import Molint`.
