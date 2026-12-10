# Repository instructions

molint is a Go analyzer that enforces samber/mo. Absence is `mo.Option`, not a nil pointer or a trailing `bool`. An Option or a Result never holds or gives a nil it should not. Every rule, message, exemption and directive is specified in [design/rules.md](design/rules.md). The architecture and the rejected designs are in [design/implementation.md](design/implementation.md). They include why this project stopped proving pointers non-nil. Read the relevant section before changing a rule, a message, a directive, or how values are followed.

When a rule changes, change `design/rules.md` first, then its Lean proof under `proof/` if it has one, then its fixtures under `testdata/src/`, then the code. Keep the README and `skills/molint-authoring/SKILL.md` in sync with the rules. The skill is installed by `molint skill install`, so a stale one misleads every agent that reads it. A release bumps the version in the README's install instructions and the skill's "Written against" line together. `skills/skills_test.go` fails when they differ.

Run `go test ./...` for Go changes and `mise x -- ./test_all.sh` before claiming the full repository gate passes. It runs golangci-lint, `declscope shrink`, declscope, the coverage floor, the Lean proofs, and the controls that seed a bug for each check.

This repository runs declscope on itself with `qualify: ondemand` and `exported: true`. Read `.agents/skills/declscope-authoring/SKILL.md` before adding, naming, or moving a declaration.

The pairing rule of `return-nil` (`internal/flow/pair.go`) is proved sound in Lean, under `proof/`: on any graph that passes `Prog.wf`, whatever its loops, a report means some path returns the nil pointer with the bad second result. A differential test, under the build tag `leanmodel`, holds the Go rule to the Lean port. Read `.agents/skills/lean-proofs/SKILL.md` before changing `internal/flow/pair.go` or anything in `proof/`. `./proof/verify.sh` builds the proofs, and `scripts/controls.sh` seeds a bug for each check.

The `result-zero` rule for a store after the address escapes (`internal/flow/escape.go`) is proved sound and complete in Lean as well, under `proof/Molint/ResultZeroEscape/`, and `TestResultZeroEscapeAgreesWithLean` holds the Go rule to its port. Read the same skill before changing it.
