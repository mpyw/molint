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
baselined=""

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
    # A command that fails on the unmodified tree would catch every bug, so
    # each distinct command must first pass with none seeded.
    if ! grep -qxF -- "$*" <<<"$baselined"; then
        if ! "$@" >/dev/null 2>&1; then
            echo "BROKEN $name: the check fails with no bug seeded"
            failed=1
            return
        fi
        baselined+="$*"$'\n'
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

# The return store: a return is judged on the value it stores.
retstorediff=(go test -tags leanmodel -count=1 -run TestReturnStoreAgreesWithLean ./internal)

control "a return is judged on the value it loads, not the one it stores" internal/flow/return.go \
    's/return in\.Val/return v/' \
    "${retstorediff[@]}"
control --lean "the Lean rule reports a stored value from outside" proof/Molint/ReturnStore/Rule.lean \
    's/prog\.stored == \.nilC/prog.stored != .lit/' \
    "${retstorediff[@]}"

# The proofs. Each bug builds the model but breaks a theorem, which
# verify.sh must see.
control "the return store's rule reports a value from outside" proof/Molint/ReturnStore/Rule.lean \
    's/prog\.stored == \.nilC/prog.stored != .lit/' \
    ./proof/verify.sh
control "the rule's bad pointer drops the allocation test" proof/Molint/Pairing/Rule.lean \
    's/a\.ref == \.nilC \|\| \(a\.flag && a\.ref\.mayBeNil\)/a.ref == .nilC || a.flag/' \
    ./proof/verify.sh
control "the rule stops at the first edge, so a run is missed" proof/Molint/Pairing/Rule.lean \
    's/if r\.1 then \(true, r\.2\) else edgeLoop rec prog blk p g ks r\.2/if r.1 then (true, r.2) else (false, r.2)/' \
    ./proof/verify.sh
control "the rule runs out of depth, so a run is missed" proof/Molint/Pairing/Rule.lean \
    's/def Prog\.fuel \(prog : Prog\) : Nat := 2 \* \(prog\.n \+ 3\) \* \(prog\.n \+ 3\) \+ 2/def Prog.fuel (prog : Prog) : Nat := 2/' \
    ./proof/verify.sh
control "a pair already seen is reported, so a report is false" proof/Molint/Pairing/Rule.lean \
    's/if key ∈ seen then \(false, seen\)/if key ∈ seen then (true, seen)/' \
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

# The proofs were rebuilt with each bug above. Leave molintmodel built from
# the real files.
rebuild_lean

echo "ran $ran of $place controls (shard $shard)"
exit $failed
