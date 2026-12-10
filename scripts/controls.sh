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
lsdiff=(go test -tags leanmodel -count=1 -run TestLocalStoreAgreesWithLean ./internal)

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

# The loads of a variable that SSA does not lift: Tracer.followed and
# storesReaching, held to proof/Molint/LocalStore by
# TestLocalStoreAgreesWithLean.
control "every variable is followed" internal/flow/tracer.go \
    's/f = tracerFollows\(a, a\.Referrers\(\), false\)/f = true/' \
    "${lsdiff[@]}"
control "a literal that stores into the variable is followed" internal/flow/tracer.go \
    's/if onlyLoads \|\| r\.Val == addr \{/if r.Val == addr {/' \
    "${lsdiff[@]}"
control "an address passed on is followed" internal/flow/tracer.go \
    's/default:\n\t\t\treturn false\n\t\t\}\n\t\}\n\treturn true/default:\n\t\t\tcontinue\n\t\t}\n\t}\n\treturn true/' \
    "${lsdiff[@]}"
control "a store is judged where the load is, not where it is" internal/flow/tracer.go \
    's/t\.Is\(d\.value, SiteAt\(d\.block\)\)/t.Is(d.value, SiteAt(load.Block()))/' \
    "${lsdiff[@]}"
control "the allocation is no store of the zero value" internal/flow/store.go \
    's/case \*ssa\.Alloc:\n\t\tif in == a \{/case *ssa.Alloc:\n\t\tif in == a \&\& false {/' \
    "${lsdiff[@]}"
control "only the last store the walk found is kept" internal/flow/store.go \
    's/out = append\(out, d\)\n\t\t\treturn/out = append(out[:0], d)\n\t\t\treturn/' \
    "${lsdiff[@]}"
control "a block with no store sends the walk to its first predecessor only" internal/flow/store.go \
    's/for _, p := range b\.Preds \{\n\t\t\tif !seen\[p\]/for _, p := range b.Preds[:min(1, len(b.Preds))] {\n\t\t\tif !seen[p]/' \
    "${lsdiff[@]}"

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

control --lean "the Lean port ignores the allocation as a store" proof/Molint/LocalStore/Rule.lean \
    's/\| \.alloc => true\n  \| \.store _ _ => true/| .alloc => false\n  | .store _ _ => true/' \
    "${lsdiff[@]}"
control --lean "the Lean port reads the first predecessor only" proof/Molint/LocalStore/Rule.lean \
    's/\(prog\.preds b\)\.foldl/((prog.preds b).take 1).foldl/' \
    "${lsdiff[@]}"
control --lean "the Lean port takes a value from outside for nil" proof/Molint/LocalStore/Rule.lean \
    's/\| \.absent => op == \.nilC/| .absent => op != .built/' \
    "${lsdiff[@]}"
control --lean "the Lean port distrusts a check that an &T{} is nil" proof/Molint/LocalStore/Rule.lean \
    's/\| \.isNil => true/| .isNil => op != .built/' \
    "${lsdiff[@]}"
control --lean "the Lean port runs out of depth in the walk" proof/Molint/LocalStore/Rule.lean \
    's/prog\.storesWalk \(prog\.n \+ 1\)/prog.storesWalk 2/' \
    "${lsdiff[@]}"
control --lean "the Lean port follows every variable" proof/Molint/LocalStore/Model.lean \
    's/def Prog\.followed \(prog : Prog\) : Bool := prog\.escape\.followed/def Prog.followed (prog : Prog) : Bool := true/' \
    "${lsdiff[@]}"
control --lean "the Lean port follows a literal that stores into the variable" proof/Molint/LocalStore/Model.lean \
    's/\| \.storesInto => false/| .storesInto => true/' \
    "${lsdiff[@]}"
control --lean "the Lean model answers that every local store program is well-formed" proof/Molint/LocalStore/Json.lean \
    's/\("wf", toJson prog\.wf\)/("wf", toJson true)/' \
    "${lsdiff[@]}"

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

control "the rule's bad operand takes a value from outside for nil" proof/Molint/LocalStore/Rule.lean \
    's/\| \.absent => op == \.nilC/| .absent => op != .built/' \
    ./proof/verify.sh
control "the model follows a literal that stores into the variable" proof/Molint/LocalStore/Model.lean \
    's/\| \.storesInto => false/| .storesInto => true/' \
    ./proof/verify.sh
control "well-formedness drops the dead-check clause" proof/Molint/LocalStore/Model.lean \
    's/, \("deadCheck", prog\.deadOk\)//' \
    ./proof/verify.sh
control "well-formedness drops the holds clause" proof/Molint/LocalStore/Model.lean \
    's/, \("holds", prog\.holdsOk\)//' \
    ./proof/verify.sh
control "a local store proof skips the kernel's check" proof/Molint/LocalStore/Counter.lean \
    's/\nnamespace Molint\.LocalStore\n/\nset_option debug.skipKernelTC true\n\nnamespace Molint.LocalStore\n/' \
    ./proof/verify.sh
control "a local store proof file is not imported" proof/Molint.lean \
    's/import Molint\.LocalStore\.Counter\n//' \
    ./proof/verify.sh

# The proofs were rebuilt with each bug above. Leave molintmodel built from
# the real files.
rebuild_lean

echo "ran $ran of $place controls (shard $shard)"
exit $failed
