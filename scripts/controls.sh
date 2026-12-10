#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It needs the Lean model built: cd proof && lake build. Each control edits
# a file in place, so run it in a checkout of your own, and keep the tree
# clean: the file is restored from a backup, not from git.

set -uo pipefail
cd "$(dirname "$0")/.."

export MOLINT_LEAN_MODEL="$PWD/proof/.lake/build/bin/molintmodel"
failed=0

# MOLINT_CONTROLS_SHARD=k/n runs only the controls whose place in this file
# is k modulo n, counting from 1, so n runs, one per k, run each control
# once. Each control edits a file in place, so shards run in parallel only
# in checkouts of their own, as CI's jobs are. Unset, all run.
shard=${MOLINT_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "MOLINT_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
place=0 ran=0

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# With --lean, the bug is in the Lean model. molintmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then molintmodel is built again from the restored file, so that
# later controls run the real model.
control() {
    place=$((place + 1))
    if [ $(((place - 1) % shard_n + 1)) -ne "$shard_k" ]; then
        return
    fi
    ran=$((ran + 1))
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    local name="$1" file="$2" subst="$3"
    shift 3
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        failed=1
        return
    fi
    local backup
    backup=$(mktemp)
    cp "$file" "$backup"
    perl -0pi -e "$subst" "$file"
    if cmp -s "$file" "$backup"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        failed=1
    elif $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
        failed=1
    elif "$@" >/dev/null 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
        failed=1
    else
        echo "caught $name"
    fi
    cp "$backup" "$file"
    rm -f "$backup"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
        failed=1
    fi
}

rebuild_lean() { (cd proof && lake build molintmodel >/dev/null 2>&1); }

leandiff=(go test -tags leanmodel -count=1 -run TestPairingAgreesWithLean ./internal)
rzescape=(go test -tags leanmodel -count=1 -run TestResultZeroEscapeAgreesWithLean ./internal)

# The Go rule. Each bug is a plausible slip in internal/flow/pair.go, and the
# differential test must see it on some generated function.
control "a check on either result stops the pair only when both are checked" internal/flow/pair.go \
    's/if pNonNil \|\| gNonNil \{/if pNonNil && gNonNil {/' \
    "${leandiff[@]}"
control "a pair already seen is reported" internal/flow/pair.go \
    's/if seen\[key\] \{\n\t\t\treturn false/if seen[key] {\n\t\t\treturn true/' \
    "${leandiff[@]}"
control "an allocation may be nil" internal/flow/pair.go \
    's/(case \*ssa\.Alloc, \*ssa\.MakeInterface:\n\t\treturn )false/${1}true/' \
    "${leandiff[@]}"
control "an edge forgets that a φ was checked nil" internal/flow/pair.go \
    's/\[\]Site\{e\}, a\.checkedNil\}\}/[]Site{e}, false}}/' \
    "${leandiff[@]}"
control "a φ checked nil is taken as the constant" internal/flow/pair.go \
    's/if _, ok := a\.v\.\(\*ssa\.Phi\); ok \{/if _, ok := a.v.(*ssa.Phi); ok && false {/' \
    "${leandiff[@]}"
control "a φ is followed along its first edge only" internal/flow/pair.go \
    's/range blk\.Preds \{/range blk.Preds[:1] {/' \
    "${leandiff[@]}"
control "the block is the pointer's before the result's" internal/flow/pair.go \
    's/if phi, ok := g\.v\.\(\*ssa\.Phi\); ok \{/if phi, ok := p.v.(*ssa.Phi); ok {/; s/\} else if phi, ok := p\.v\.\(\*ssa\.Phi\); ok \{/} else if phi, ok := g.v.(*ssa.Phi); ok {/' \
    "${leandiff[@]}"
control "a pair is bad when either value is" internal/flow/pair.go \
    's/return pairBad\(pt, p\) && pairBad\(gt, g\)/return pairBad(pt, p) || pairBad(gt, g)/' \
    "${leandiff[@]}"
control "a φ checked nil makes no value nil" internal/flow/pair.go \
    's/ \|\| a\.checkedNil && pairMayBeNil\(a\.v\)//' \
    "${leandiff[@]}"
control "a check that u is not nil settles nothing" internal/flow/pair.go \
    's/return a, nonNil$/return a, nonNil && false/m' \
    "${leandiff[@]}"

# The Go rule after the address escapes. Each bug is a plausible slip in
# internal/flow/escape.go, or in the walk it uses, and the differential test
# must see it on some generated function.
control "an ordinary call does not stop the walk" internal/flow/escape.go \
    's/return !ok \|\| !escapePlainBuiltin\(b\.Name\(\)\)/return ok \&\& !escapePlainBuiltin(b.Name())/' \
    "${rzescape[@]}"
control "only a call that takes the address stops the walk" internal/flow/escape.go \
    's/return !ok \|\| !escapePlainBuiltin\(b\.Name\(\)\)/return (!ok || !escapePlainBuiltin(b.Name())) \&\& slices.Contains(in.Call.Args, ssa.Value(a))/' \
    "${rzescape[@]}"
control "a channel receive does not stop the walk" internal/flow/escape.go \
    's/return in\.Op == token\.ARROW/return in.Op == token.ARROW \&\& false/' \
    "${rzescape[@]}"
control "a store through a pointer of the same type does not stop the walk" internal/flow/escape.go \
    's/return escapeMayAlias\(a, in\.Addr\)/return escapeMayAlias(a, in.Addr) \&\& false/' \
    "${rzescape[@]}"
control "an instruction the rule does not list does not stop the walk" internal/flow/escape.go \
    's/(\*ssa\.TypeAssert:\n\t\treturn false\n\t\}\n\treturn )true/${1}false/' \
    "${rzescape[@]}"
control "no instruction stops the walk" internal/flow/escape.go \
    's/bool \{ return escapeInterrupts\(a, in\) \}/bool { return escapeInterrupts(a, in) \&\& false }/' \
    "${rzescape[@]}"
control "a load that only stores back into the variable is a read" internal/flow/escape.go \
    's/return len\(refs\) > 0/return false/' \
    "${rzescape[@]}"
control "an escape later in the block of the store counts as before it" internal/flow/escape.go \
    's/slices\.Index\(b\.Instrs, e\) < slices\.Index/slices.Index(b.Instrs, e) > slices.Index/' \
    "${rzescape[@]}"
control "the block of an escape is reached from it with no edge" internal/flow/escape.go \
    's/work := slices\.Clone\(b\.Succs\)/work := []*ssa.BasicBlock{b}/' \
    "${rzescape[@]}"
control "a store is reported whether or not the address escaped before it" internal/resultzero.go \
    's/if readAfterEscape\(a, in\) \{/if readAfterEscape(a, in) || true {/' \
    "${rzescape[@]}"
control "a function literal that only loads the variable takes its address out" internal/flow/tracer.go \
    's/!tracerFollows\(fn\.FreeVars\[i\], fn\.FreeVars\[i\]\.Referrers\(\), true\)/(!tracerFollows(fn.FreeVars[i], fn.FreeVars[i].Referrers(), true) || true)/' \
    "${rzescape[@]}"
control "storing the address in a field does not take it out" internal/flow/tracer.go \
    's/if onlyLoads \|\| r\.Val == addr \{/if onlyLoads {/' \
    "${rzescape[@]}"
control "the walk goes back along the first predecessor only" internal/flow/store.go \
    's/for _, p := range b\.Preds \{/for _, p := range b.Preds[:min(1, len(b.Preds))] {/' \
    "${rzescape[@]}"
control "a store is found only when every path from it is clean" internal/flow/store.go \
    's/var out \[\]storeDef\n\tseen := /var out []storeDef\n\tdead := false\n\tseen := /; s/if stopped \{\n\t\t\treturn\n\t\t\}/if stopped {\n\t\t\tdead = true\n\t\t\treturn\n\t\t}/; s/walk\(b, end\)\n\treturn out/walk(b, end)\n\tif dead {\n\t\treturn nil\n\t}\n\treturn out/' \
    "${rzescape[@]}"
control "the block of the read is not entered again by a loop" internal/flow/store.go \
    's/walk\(b, end\)\n\treturn out/seen[b] = true\n\twalk(b, end)\n\treturn out/' \
    "${rzescape[@]}"

# The Lean port. The proofs hold for any rule that passes the checks of
# Prog.wf, since a theorem is about the rule it reads, so a bug in the port
# that lake build accepts is seen only by the differential test.
control --lean "the Lean port keeps a u == nil on a non-φ value as it was" proof/Molint/Pairing/Rule.lean \
    's/\| _ => \(\{ ref := \.nilC, check := \.absent, flag := a\.flag \}, false\)/| _ => ({ a with check := .absent }, false)/' \
    "${leandiff[@]}"
control --lean "the Lean port forgets a φ that was checked to be nil" proof/Molint/Pairing/Rule.lean \
    's/a\.ref == \.nilC \|\| \(a\.flag && a\.ref\.mayBeNil\)/a.ref == .nilC/' \
    "${leandiff[@]}"
control --lean "the Lean port takes the pointer's block before the result's" proof/Molint/Pairing/Rule.lean \
    's/  match g with\n  \| \.phi z => some z\n  \| _ =>\n    match p\.ref with\n    \| \.phi z => some z\n    \| _ => none/  match p.ref with\n  | .phi z => some z\n  | _ =>\n    match g with\n    | .phi z => some z\n    | _ => none/' \
    "${leandiff[@]}"
control --lean "the Lean port stops at the first edge" proof/Molint/Pairing/Rule.lean \
    's/if r\.1 then \(true, r\.2\) else edgeLoop rec prog blk p g ks r\.2/if r.1 then (true, r.2) else (false, r.2)/' \
    "${leandiff[@]}"
control --lean "the Lean port runs out of depth" proof/Molint/Pairing/Rule.lean \
    's/def Prog\.fuel \(prog : Prog\) : Nat := 2 \* \(prog\.n \+ 3\) \* \(prog\.n \+ 3\) \+ 2/def Prog.fuel (prog : Prog) : Nat := 2/' \
    "${leandiff[@]}"
control --lean "the Lean model answers that every program is well-formed" proof/Main.lean \
    's/let wf := prog\.wf/let wf := true/' \
    "${leandiff[@]}"

control --lean "the Lean port counts an escape later in the block as before the store" proof/Molint/ResultZeroEscape/Rule.lean \
    's/decide \(e\.2 < i\)/decide (e.2 > i)/' \
    "${rzescape[@]}"
control --lean "the Lean port does not stop at a call that takes the address" proof/Molint/ResultZeroEscape/Model.lean \
    's/(\| \.call => true\n  \| \.pass => )true/${1}false/' \
    "${rzescape[@]}"
control --lean "the Lean port does not stop at a call" proof/Molint/ResultZeroEscape/Model.lean \
    's/(def Op\.stops : Op → Bool\n  \| \.call => )true/${1}false/' \
    "${rzescape[@]}"
control --lean "the Lean port goes back along the first predecessor only" proof/Molint/ResultZeroEscape/Rule.lean \
    's/\| \.opened => prog\.preds q/| .opened => (prog.preds q).take 1/' \
    "${rzescape[@]}"
control --lean "the Lean port takes a call that passes the address for a read" proof/Molint/ResultZeroEscape/Rule.lean \
    's/prog\.slotsWhere \(· == \.read\)/prog.slotsWhere fun o => o == .read || o == .pass/' \
    "${rzescape[@]}"
control --lean "the Lean port reports a store the address did not escape before" proof/Molint/ResultZeroEscape/Rule.lean \
    's/reached\.contains s && prog\.escapeBefore s\.1 s\.2/reached.contains s/' \
    "${rzescape[@]}"
control --lean "the Lean port runs out of rounds" proof/Molint/ResultZeroEscape/Model.lean \
    's/close prog\.n step \(prog\.n \+ 1\) \(closeStep prog\.n step init\)/close prog.n step 1 (closeStep prog.n step init)/' \
    "${rzescape[@]}"
control --lean "the Lean model answers that every program of the escape rule is well-formed" proof/Main.lean \
    's/\("wf", toJson prog\.wf\),\n    \("reported"/("wf", toJson true),\n    ("reported"/' \
    "${rzescape[@]}"
control --lean "the Lean port drops the allocation clauses of well-formedness" proof/Molint/ResultZeroEscape/Model.lean \
    's/  && decide \(prog\.opAt \(0, 0\) = \.alloc\)\n//; s/decide \(prog\.opAt \(b, i\) ≠ \.alloc\) \|\| \(b == 0 && i == 0\)/true/' \
    "${rzescape[@]}"

# The proofs. Each bug builds the model but breaks a theorem, which
# verify.sh must see.
control "the rule's bad pointer drops the allocation test" proof/Molint/Pairing/Rule.lean \
    's/a\.ref == \.nilC \|\| \(a\.flag && a\.ref\.mayBeNil\)/a.ref == .nilC || a.flag/' \
    ./proof/verify.sh
control "well-formedness drops the coherence clause" proof/Molint/Pairing/Model.lean \
    's/  && prog\.retP\.deadFree prog\.retCheck\n  && prog\.retS\.placed prog prog\.ret\n  && prog\.retP\.coh prog\.retS\n/  \&\& prog.retP.deadFree prog.retCheck\n  \&\& prog.retS.placed prog prog.ret\n/' \
    ./proof/verify.sh
control "a proof skips the kernel's check" proof/Molint/Pairing/Counter.lean \
    's/\nnamespace Molint\.Pairing\n/\nset_option debug.skipKernelTC true\n\nnamespace Molint.Pairing\n/' \
    ./proof/verify.sh
control "a proof file is not imported" proof/Molint.lean \
    's/import Molint\.Pairing\.Counter\n//' \
    ./proof/verify.sh

control "a hold of the address is no escape in the rule" proof/Molint/ResultZeroEscape/Model.lean \
    's/(def Op\.escapes : Op → Bool\n  \| \.hold => )true/${1}false/' \
    ./proof/verify.sh
control "the rule runs out of rounds" proof/Molint/ResultZeroEscape/Model.lean \
    's/close prog\.n step \(prog\.n \+ 1\) \(closeStep prog\.n step init\)/close prog.n step 1 (closeStep prog.n step init)/' \
    ./proof/verify.sh
control "the rule takes a call that passes the address for a read" proof/Molint/ResultZeroEscape/Rule.lean \
    's/prog\.slotsWhere \(· == \.read\)/prog.slotsWhere fun o => o == .read || o == .pass/' \
    ./proof/verify.sh
control "well-formedness drops the clause that no other allocation exists" proof/Molint/ResultZeroEscape/Model.lean \
    's/decide \(prog\.opAt \(b, i\) ≠ \.alloc\) \|\| \(b == 0 && i == 0\)/true/' \
    ./proof/verify.sh
control "a proof of the escape rule skips the kernel's check" proof/Molint/ResultZeroEscape/Counter.lean \
    's/\nnamespace Molint\.ResultZeroEscape\n/\nset_option debug.skipKernelTC true\n\nnamespace Molint.ResultZeroEscape\n/' \
    ./proof/verify.sh
control "a proof file of the escape rule is not imported" proof/Molint.lean \
    's/import Molint\.ResultZeroEscape\.Counter\n//' \
    ./proof/verify.sh

# The proofs were rebuilt with each bug above. Leave molintmodel built from
# the real files.
rebuild_lean

echo "ran $ran of $place controls (shard $shard)"
exit $failed
