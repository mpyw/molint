# Implementation notes

This file records design decisions and implementation details. The short, always-loaded instructions are in [AGENTS.md](../AGENTS.md). What molint reports is specified in [rules.md](rules.md). The history of the decisions is in [#1](https://github.com/mpyw/molint/issues/1).

## Project overview

**molint** is a Go linter that enforces [samber/mo](https://github.com/samber/mo). It is built on [`go/analysis`](https://pkg.go.dev/golang.org/x/tools/go/analysis) and [`buildssa`](https://pkg.go.dev/golang.org/x/tools/go/analysis/passes/buildssa).

It reads the shape of signatures, and follows values only inside one function. It has no analysis facts, so it does not analyze dependencies. Finding nil panics across functions is left to [nilaway](https://github.com/uber-go/nilaway).

## Architecture

```text
analyzer.go              Analyzer, with one flag per rule, and New, which takes a Config instead
plugin/                  the golangci-lint module plugin: the settings, read into a Config for New
skills/                  the agent skills, installed by `molint skill install`, and Set, which embeds them
cmd/molint/              singlechecker entry point, the skill subcommand, and -V=full
internal/                the rules: one flat package, one namespace per file
  run.go                 Run: every rule over the package, then the reports in order
  checker.go             the per-pass state, and reporting through the directives
  config.go              Config: which rules are on
  implementing.go        the methods that implement an interface, which some rules exempt
  shape.go               return-bool and return-error
  returnnil.go           return-nil
  calls.go               the loop over static calls, for the rules about mo calls
  wrapnil.go             wrap-nil
  unwrapnil.go           unwrap-nil
  unwrapdiscard.go       unwrap-discard
  resultzero.go          result-zero
  fieldnil.go            field-nil-store and field-nil-compare
internal/rule/           the rule names, shared by flags, messages and directives
internal/directive/      //molint: comments
internal/flow/           following a value back through one function
internal/nilcheck/       what the nil checks above a block say about a value
internal/typeutil/       type questions, samber/mo, and how messages spell types
```

The rules share one pass's state and nothing else, so they sit in one flat package with a file each. The file boundaries are checked by declscope.

Everything that stands alone has its own package:

| Package | Why it stands alone |
| --- | --- |
| `rule` | Names only. Flags, messages and directives all spell them |
| `directive` | Reads comments and source text only |
| `flow` | Reads SSA only. It knows nothing of rules or of samber/mo |
| `nilcheck` | Reads branches and dominators only |
| `typeutil` | Type questions with no state |

`plugin` builds its own copy of the analyzer from the settings, with the rules on that the settings say. Setting the flags of `molint.Analyzer` instead would be state shared by every run in the process. It lives in the main module, since `plugin-module-register` adds no dependency beyond `golang.org/x/tools`. A nested module would need a second tag per release, and would make `declscope shrink` stand down on `internal/`.

### declscope

The repository is checked by [declscope](https://github.com/mpyw/declscope) with `qualify: ondemand` and `exported: true` (`.declscope.yaml`). `declscope shrink` runs before the analyzer.

| Rule | Why |
| --- | --- |
| No `//declscope:core` | A core file hides its names from the naming rule |
| A rule's entry point is `//declscope:shared`, with the file that calls it | `run.go` and `calls.go` call into each rule's file |
| `flow` is split by concept: `site.go`, `tracer.go`, `store.go`, `escape.go`, `return.go`, `range.go`, `pair.go` | Each name carries its file's concept, as `SiteAt`, `NilTracer`, `storesReaching`, `EscapedStoresRead`, `RangeReturns`. One file would have made every name carry `flow` |
| `nilcheck.Unknown`, `typeutil.TrailingNone` and `typeutil.Option` stay exported with no ignore | No other package names them, but each enum is incomplete without them. Since declscope 0.18.0, `shrink` judges a `const` block of one type as one set, so the other values keep them exported |

## Working with nilaway

molint and nilaway do not exclude each other. molint stops the ways of writing that make a nil. nilaway finds the nils that still reach a dereference. So a rule that needs to follow values across functions belongs to nilaway, not here.

A sample of 15 cases, with samber/mo v1.17.0 and nilaway `v0.0.0-20260918162853-acb8859b9031`, gave this:

| Case | molint | nilaway |
| --- | --- | --- |
| Code as molint asks: `Get` with `ok` checked, `MustGet`, `OrElse(guest)`, `ForEach`, `IsPresent` then `MustGet`, and the same for `mo.Result` | Nothing | Nothing |
| A map lookup dereferenced, as in `users[name].Name` | Nothing | Reported |
| nil passed as an argument, then dereferenced | Nothing | Reported |
| A field never set, dereferenced directly or through a function that returns it | Nothing | Nothing |
| `return nil`, then the result dereferenced | At the `return` | At the dereference |
| `u, _ := opt.Get()`, then `u.Name` | At `Get` | At the dereference |
| `opt.OrEmpty().Name` | Reported | Nothing |

What this means for molint:

- nilaway does not report code that follows molint's rules. It reads the `ok` of `Get` as a guard.
- Where both report one cause, molint reports the cause and nilaway the dereference. Fixing it as molint says clears both.
- A field that is never set is missed by both. molint gave up proving fields non-nil with the non-nil contract. `field-nil-store` with exhaustruct reports a nil written into a field, and `field-nil-compare` reports a field checked for nil. Only `field-nil-store` is on by default.
- nilaway does not know that `OrEmpty` gives nil for an empty Option. That is what `unwrap-nil` is for.

The sample is small. Run both over a real application before relying on these rows.

## Following a value

`flow.Tracer` tells whether a value may be a constant a rule looks for. `NilTracer` looks for nil, `TrueTracer` for the constant true, and `CheckingTracer` for any constant, such as a zero `mo.Result`.

| Value | Followed to |
| --- | --- |
| `Const` | Itself |
| `ChangeType` | Its operand |
| `Phi` | Each edge, judged at that edge |
| A load of an `Alloc` whose address is only loaded and stored | The stores that reach the load, and the `Alloc` itself as a store of the zero value |
| Anything else | Nothing. It is not a constant |

A nil check that dominates a site settles a value there. `nilcheck` reads a comparison with any zero constant, so a comparison of a struct with its zero value counts too. That is how `result-zero` stops at `if r == (mo.Result[int]{})`. A check counts where every path to the site takes one edge of its `if`. That edge may lead into a loop's header, which also has the edge that comes back from the body (#79).

A function literal that captures a variable and only loads it keeps the variable followed. One that stores into it, or any other use of its address, stops the following.

### Stores after an escape

A variable whose address escapes is not followed. `result-zero` judges its stores instead ([#37](https://github.com/mpyw/molint/issues/37)). `flow.EscapedStoresRead` lists the stores that a load of the variable reads with nothing on the way that may run other code. It walks back from each load with `storesUntil`, the walk `storesReaching` uses, plus a stop. A path that meets the stop before a store brings nothing. Then it keeps the stores that some escape can run before: an escape earlier in the store's block, or in a block that reaches it. The escapes are the uses that `tracerFollows` rejects one by one.

The stop is an allowlist. `escapeInterrupts` names the instructions that cannot run other code. Every other instruction stops the walk, so an instruction go/ssa adds later is taken as one that may run code. A store stops it when its address has `r`'s type and may be `&r`: a new variable, a global, a field and an element cannot be.

A `return r` of a named result in a function with a `defer` loads r, stores it back into r, runs the deferred calls, and loads r again. The first load only feeds that store, so it is skipped as a read. Without this, `defer func() { r = mo.Ok(1) }(); r = mo.Result[int]{}; return r` was reported, although the function returns `mo.Ok(1)`.

The `Escaped*`, `ZeroThenEscape` and `ZeroThenHold` fixtures in `testdata/src/resultzero` pin each case below, and the rule is proved in Lean under `proof/Molint/ResultZeroEscape/` (roadmap [#53](https://github.com/mpyw/molint/issues/53)): after the address escapes, any code that may run is free to write the variable, so only a zero stored with no such code on the way is reported. A report means a run reads that zero (`Prog.reports_sound`), and a run that reads it is reported (`Prog.reports_complete`). A variable declared inside a loop is made again each round, so the escape of an earlier round does not count (`declaredInLoop_silent`, issue #62).

| Design | Why not |
| --- | --- |
| Report every zero stored into an escaped variable | `r := mo.Result[int]{}; json.Unmarshal(data, &r)` is reported, and so is a loop that resets r before each decode. Both are ordinary code. The store is a reset, not a use. `every_escaped_store_unsound` shows no run reads that zero |
| Stop only at a call that takes `&r` | `holder.p = &r; r = mo.Result[int]{}; fill(); return r` is reported, although `fill` may write r through `holder.p`. So is a function whose deferred literal writes r, since the defer takes no `&r` at the return. Where the address went is not known, so any code that may run must stop the path. `only_addr_calls_stop_unsound` is the program |
| Follow the escaped variable's loads, as for a followed one | Any code that holds the address may store into it. `heldThenCall_erased` runs it: the holder writes r, and the read sees what it wrote |

### Returns

`flow.Returns` reads each `Return` of a function. A return that stores its results and loads them again is read as returning the stored values. A function with a `defer` does this. Only a return statement's own instructions may sit between the store and the load: other stores, `RunDefers`, and loads. So an assignment followed by a call is not mistaken for a return.

A range-over-func body is a synthetic function literal (`Synthetic == "range-over-func yield"`). A `return` in it stores the results into captured variables of the enclosing function. `flow.RangeReturns` maps each captured variable back to the result it holds, through the `MakeClosure` that binds it, and through nested bodies. The enclosing function's own load of those variables is not followed, since the body stores into them.

### Pairing

`flow.Pair` holds a nil pointer to the error or the bool beside it. Where either value is a φ, each incoming edge is judged on its own, with the other value read along the same edge. That repeats while φs remain, into earlier blocks. A value defined before the φ's block takes the checks on the edge too. A load of a followed variable in the φ's block, or in a block the φ's block dominates, is read along the edge as the stores that reach it on a path through that edge: the walk goes back from the load, and a path that reaches the φ's block with no store goes on into that edge's predecessor only. Reading the load this way only when it sat in the φ's block, as before, judged it whole as soon as an `if` came between the join and the return. Before a φ is taken apart, a nil check at the current sites settles the value for the whole path. A check that says not nil stops the path. A value checked to be nil that is not a φ stands for the constant from there on. A φ checked to be nil is still taken apart, with a flag that goes with each edge's value: at the end, the flagged value is nil unless it is an `Alloc` or a `MakeInterface`, which are never nil. Replacing the φ with the constant, as before, paired that nil with the other value along every edge, including an edge where the pointer is `&T{}` and the check cannot succeed. The Lean port holds the flagged rule (`flag` in `proof/Molint/Pairing/Rule.lean`), and `Prog.reports_sound` covers it: replacing the φ with the constant would report a pair that no run returns.

A bare return that loads both results from followed variables is paired along each path back to the stores, both values read on that path. The walk starts at the later load. A store into the earlier load's variable counts only once the walk has passed back over that load. Where one load dominates the other, it is the earlier one on every path. Where neither does, as for two values stored on separate branches, both orders are walked. Starting both walks at the first load in the return's block, as before, missed a store between the loads, and read a load in an earlier block as if it sat at the return.

## Fields

`field-nil-store` and `field-nil-compare` do not prove a field non-nil. They look for evidence that a field is used as optional: a nil written into it, or a check for nil on it. A field with no such evidence is trusted. That is a gap, not a hole in a contract, since nothing else relies on the field being non-nil.

| Decision | Why |
| --- | --- |
| A field left out of a composite literal is left to exhaustruct | go/ssa emits no store for it. `compLit` clears memory only when the destination is not fresh, as in `*p = S{...}` |
| Both rules live in one file | They share which fields count and how a field is spelled |
| Only fields declared in the package count | molint has no facts, so it cannot tell whether another package's file is generated. Protobuf and SDK structs are full of `*string` |
| The field is taken from the generic type's origin | A diagnostic then spells `Box[E].V` with `*E` at every instance |
| `field-nil-store` is on by default | A nil written into a field says the field is absent there, so each report is right. Without exhaustruct it misses left-out fields, but it reports nothing wrong |
| `field-nil-compare` is off by default | A check says only that someone thought the field could be nil. It reports a field set on first use, and a check made just in case on a field that is never nil. There the fix is to delete the check, not to make the field an `mo.Option` |

## Rejected designs

| Design | Why not |
| --- | --- |
| Prove every returned pointer non-nil, with facts across packages (the first nilproof) | A method that returns its receiver, as Bubble Tea models do, was most of the reports on one application |
| Make `*T` a non-nil contract everywhere: check every write, trust every read | Every gap became a nil that reaches a trusted read. Closing them needed error proofs, facts derived from dependencies, a field invariant for `mo.Option`, a list of known functions, and definite assignment with defers and package initialization. Two adversarial reviews kept finding more |
| Forbid only known nils, and trust everything else | It is neither sound nor simple, and its value over nilaway was unclear |
| Special-case samber/mo by name beyond its package path | The rules name `Some`, `Ok`, `Err`, `Get`, `OrEmpty` and `OrElse` only. Everything else is read from types |
| Look for interfaces in every package in the import graph | Whether a method is exempt would depend on what some dependency happens to import. Only the package and its direct imports count |
| A list of well-known interfaces, such as `json.Marshaler` | It is a list to maintain, for a rule that is off by default. `return-error` users write an ignore instead |
| Exempt a mo constructor held in a local variable | SSA lowers `f := mo.Some[*T]; f(nil)` to a direct call, so exempting it would take extra work to hide a real nil |
| Report an implicit conversion to an interface where it is written | SSA gives it no position. It is reported where the converted value is used |
| Report diagnostics as they are found | The signature rules run before the SSA rules, so reports came out of line order. They are sorted by position at the end of the pass |

## The command

| Decision | Why |
| --- | --- |
| `-V=full` is registered before the driver | x/tools registers a `-V` that prints `devel` for every binary, but only when no `-V` is registered yet. `go vet -vettool` reads the line to identify the tool |
| A release stamps its version with `-X main.version` | goreleaser builds every platform into `dist/` in one checkout. Each build after the first sees untracked files, so the module version the go command records reads `+dirty` |
| `versionFlag` takes its output, its exit and the executable as fields | The tests reach every branch in one process. The coverage floor leaves no room for code that only a subprocess runs |
| `init` intercepts `molint skill` and registers `-V` | The test binary runs `init` too, so both are covered. `main` only hands over to the driver |
| No exported error for a pass without SSA | A driver runs `Requires` first, so only a hand-built `analysis.Pass` meets it. `internal.errRunWithoutSSA` stays as a guard |

## Testing

```bash
go test ./...            # analysistest over testdata/src, and unit tests
mise x -- ./test_all.sh  # tests, golangci-lint, declscope shrink, declscope, specs, coverage
```

- `testdata/src/*` are analysistest packages, one or more per rule. `github.com/samber/mo` there is a stub, with bodies copied from v1.17.0.
- `analyzer_test.go` runs the default flags, `-return-error`, `-field-nil-compare`, `-return-bool=false`, and `-field-nil-store=false`. It runs a package again after restoring a flag, to prove that flags are read on each run. No test may call `t.Parallel`, since the flags are global.
- A directive without a reason cannot be pinned in a fixture: the expectation comment on its line would be read as the reason. `internal/directive` tests it.
- **Coverage is held at 99.5% of statements** (`coverage.sh`). The only statements left are in `main`, which hands over to the driver. Code no input reaches is deleted, not excluded.

### Proofs

`proof/` holds the Lean proofs of the rules that reason about paths, and `proof/INVARIANTS.md` lists what each theorem assumes and what is still open. `proof/verify.sh` is the gate, and a differential test holds the Go rule to the Lean port. **When a proved rule changes, change its Lean model first.**

The repository used to hold FSL specs of these rules and verified them with `fslc`. They were removed when the verifier became unavailable to CI. The specs are readable in the git history at 2ab8960. The roadmap issue [#53](https://github.com/mpyw/molint/issues/53) maps each spec's claims to the Lean theorem that covers them. The return store is proved: `agree_iff_no_writes` says the verdict tracks the run exactly when no deferred literal writes the result, and the two accepted gaps are theorems. The rules for nil values and for `result-zero` of a lifted variable are proved, the second as the first with the zero `mo.Result` for nil. The loads of variables SSA does not lift are in `proof/Molint/Memory/`: the pairing walks are ported, each rejected rule (`pairing_load_whole`, `pairing_bare_return`, `result_zero_nokill`) is a counterexample theorem, a report on a program that passes `Memory.Prog.wf` is a run (`Memory.Prog.reports_sound`), and a run that returns the pair is reported (`Memory.Prog.reports_complete`, `Memory.Prog.reports_iff`), so `pairing_load` and `pairing_stores` are proved in full. `result-zero` after the address escapes is proved sound and complete in `proof/Molint/ResultZeroEscape/`. The load of one variable that SSA does not lift is proved sound and complete in `proof/Molint/LocalStore/` (`reports_sound`, `reports_complete`), with the rejected rules `local_store_escape` and `local_store_last` as counterexample theorems (`escape_unsound`, `last_store_incomplete`).
