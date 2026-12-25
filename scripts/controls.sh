#!/usr/bin/env bash
# Seeds known bugs one at a time and requires a check to catch each one.
# A check that still passes with its bug seeded proves nothing, so this
# fails when one does, or when a bug no longer applies to the code.
#
# It needs the Lean model built: cd proof && lake build. A bug in a Go file
# is never written to the checkout. A bug in any other file is written in
# place and restored from a backup, not from git, so keep the tree clean.

set -uo pipefail
cd "$(dirname "$0")/.."

export MOLINT_LEAN_MODEL="$PWD/proof/.lake/build/bin/molintmodel"

# MOLINT_CONTROLS_SHARD=k/n runs only the controls whose place in this file
# is k modulo n, counting from 1, so n runs, one per k, run each control
# once. Controls on files other than Go files edit them in place, so shards
# run in parallel only in checkouts of their own, as CI's jobs are. Unset,
# all run.
shard=${MOLINT_CONTROLS_SHARD:-1/1}
if ! [[ $shard =~ ^([1-9][0-9]*)/([1-9][0-9]*)$ ]] || [ "${BASH_REMATCH[1]}" -gt "${BASH_REMATCH[2]}" ]; then
    echo "MOLINT_CONTROLS_SHARD is $shard, not k/n with 1 <= k <= n, such as 2/4" >&2
    exit 2
fi
shard_k=${BASH_REMATCH[1]} shard_n=${BASH_REMATCH[2]}
# MOLINT_CONTROLS_JOBS is how many controls on Go files run at once. The
# default is the number of CPUs.
jobs_max=${MOLINT_CONTROLS_JOBS:-$(getconf _NPROCESSORS_ONLN 2>/dev/null || echo 2)}
if ! [[ $jobs_max =~ ^[1-9][0-9]*$ ]]; then
    echo "MOLINT_CONTROLS_JOBS is $jobs_max, not a positive number" >&2
    exit 2
fi

# Colors on a terminal and in GitHub Actions, unless NO_COLOR is set.
c_green= c_red= c_yellow= c_dim= c_off=
if [ -z "${NO_COLOR:-}" ] && { [ -t 1 ] || [ "${GITHUB_ACTIONS:-}" = true ]; }; then
    c_green=$'\033[32m' c_red=$'\033[1;31m' c_yellow=$'\033[33m' c_dim=$'\033[2m' c_off=$'\033[0m'
fi

# Each control writes its outcome to $work/<place>, then the seconds it took to
# $work/<place>.secs. A line is printed as each finishes, and the outcomes in
# the order of this file once all have.
work=$(mktemp -d)
place=0 ran=0 counting=false finished=0 start=$SECONDS
running=()

# control [--lean] <name> <file> <perl substitution> <command that must fail>
#
# A bug in a Go file is never written to the checkout. The edited copy reaches
# the go command through -overlay, set in GOFLAGS so that the go commands the
# tests start build it too. So controls on Go files run in parallel. The
# oracle's nested go build clears GOFLAGS, but it reads the runtime from
# leanmodel.RuntimeSource, which go:embed takes through the overlay.
#
# A bug in any other file is written in place, so it runs alone: the running
# controls finish first, and later ones wait for it.
#
# With --lean, the bug is in the Lean model. molintmodel is built with it,
# and the bug must still build, so that the command catches it, not lake
# build. Then molintmodel is built again from the restored file, so that
# later controls run the real model. A bug in a Go file must compile too:
# the test binary is built before the command runs, so that a compile error
# is not taken for the check catching the bug.
control() {
    place=$((place + 1))
    if [ $(((place - 1) % shard_n + 1)) -ne "$shard_k" ]; then
        return
    fi
    local lean=false
    if [ "$1" = --lean ]; then
        lean=true
        shift
    fi
    # MOLINT_CONTROLS_FILTER is an extended regular expression: only the
    # controls whose name matches run. A shard still counts every control, so
    # the filter does not move a control to another shard.
    if [ -n "${MOLINT_CONTROLS_FILTER:-}" ] && ! [[ $1 =~ $MOLINT_CONTROLS_FILTER ]]; then
        return
    fi
    ran=$((ran + 1))
    if $counting; then
        return
    fi
    if ! $lean && [[ $2 == *.go ]]; then
        while [ "$(jobs -rp | wc -l)" -ge "$jobs_max" ]; do
            print_finished
            sleep 0.2
        done
        timed overlay_control "$@" &
        running+=("$place")
    else
        if [ ${#running[@]} -gt 0 ]; then
            progress "${c_dim}$(printf "%-12s" waiting)${c_off}" "for $(jobs -rp | wc -l | tr -d " ") running controls, to run $1 alone"
            while [ ${#running[@]} -gt 0 ]; do
                print_finished
                sleep 0.2
            done
        fi
        wait
        running+=("$place")
        timed in_place_control "$lean" "$@"
        print_finished
    fi
}

# timed <function> <args> runs a control, writing its outcome and the seconds
# it took.
timed() {
    local t0=$SECONDS
    "$@" >"$work/$place" 2>&1
    echo $((SECONDS - t0)) >"$work/$place.secs"
}

# print_finished prints a line for each running control that has finished.
print_finished() {
    local p line still=()
    for p in ${running[@]+"${running[@]}"}; do
        if [ ! -f "$work/$p.secs" ]; then
            still+=("$p")
            continue
        fi
        finished=$((finished + 1))
        if [ ! -s "$work/$p" ]; then
            echo "BROKEN control $p: it wrote no outcome" >"$work/$p"
        fi
        while IFS= read -r line; do
            progress "$(colored "${line%% *}")" "${line#* }  ${c_dim}$(cat "$work/$p.secs")s${c_off}"
        done <"$work/$p"
    done
    running=(${still[@]+"${still[@]}"})
}

# progress <kind> <text> prints a line with the count of finished controls and
# the time since the start.
progress() {
    local secs=$((SECONDS - start))
    printf '%s%*d/%d  %d:%02d%s  %-12s  %s\n' "$c_dim" "${#total}" "$finished" "$total" \
        $((secs / 60)) $((secs % 60)) "$c_off" "$1" "$2"
}

colored() {
    case $1 in
    caught) printf '%s%-12s%s' "$c_green" "$1" "$c_off" ;;
    MISSED) printf '%s%-12s%s' "$c_red" "$1" "$c_off" ;;
    *) printf '%s%-12s%s' "$c_yellow" "$1" "$c_off" ;;
    esac
}

# baseline <name> <command> runs the command with no bug seeded. A command
# that fails on the unmodified tree would catch every bug, so each distinct
# command must pass first. It runs once: the first control to make its folder
# runs it, and the others wait for its result. No bug is in the checkout while
# it runs, since a control that edits in place waits for the others first.
baseline() {
    local name="$1"
    shift
    local dir out
    dir="$work/baseline.$(printf '%s' "$*" | cksum | tr ' ' _)"
    if mkdir "$dir" 2>/dev/null; then
        if out=$("$@" 2>&1); then
            echo ok >"$dir/result.tmp"
        else
            { echo failed; tail -n 20 <<<"$out" | sed 's/^/    /'; } >"$dir/result.tmp"
        fi
        mv "$dir/result.tmp" "$dir/result"
    fi
    while [ ! -f "$dir/result" ]; do
        sleep 0.2
    done
    if [ "$(head -n 1 "$dir/result")" != ok ]; then
        echo "BROKEN $name: the check fails with no bug seeded"
        tail -n +2 "$dir/result"
        return 1
    fi
}

# seed <name> <file> <perl substitution> <copy> writes the file with the bug to
# copy. It prints why the control proves nothing when the bug does not apply.
seed() {
    local name="$1" file="$2" subst="$3" copy="$4"
    if [ ! -f "$file" ]; then
        echo "BROKEN $name: no file $file"
        return 1
    fi
    cp "$file" "$copy"
    perl -0pi -e "$subst" "$copy"
    if cmp -s "$file" "$copy"; then
        echo "INCONCLUSIVE $name: the bug no longer applies to $file"
        return 1
    fi
}

# check <name> <log> <command> runs the command that must fail. A test that
# times out also fails, but proves nothing about the bug.
check() {
    local name="$1" log="$2"
    shift 2
    if "$@" >"$log" 2>&1; then
        echo "MISSED $name: the check passed with the bug seeded"
    elif grep -q 'test timed out after' "$log"; then
        echo "INCONCLUSIVE $name: the check timed out, so it proves nothing"
    else
        echo "caught $name"
    fi
}

overlay_control() {
    local name="$1" file="$2" subst="$3"
    shift 3
    local dir copy
    dir=$(mktemp -d "$work/overlay.XXXXXX")
    copy="$dir/$(basename "$file")"
    seed "$name" "$file" "$subst" "$copy" || return
    baseline "$name" "$@" || return
    printf '{"Replace":{"%s":"%s"}}\n' "$PWD/$file" "$copy" >"$dir/overlay.json"
    export GOFLAGS="${GOFLAGS:+$GOFLAGS }-overlay=$dir/overlay.json"
    if ! go test -tags leanmodel -c -o /dev/null ./internal >/dev/null 2>&1; then
        echo "BROKEN $name: the code doesn't compile with the bug, so the compiler catches it, not the check"
    else
        check "$name" "$dir/log" "$@"
    fi
}

in_place_control() {
    local lean="$1" name="$2" file="$3" subst="$4"
    shift 4
    local seeded
    seeded=$(mktemp "$work/seeded.XXXXXX")
    seed "$name" "$file" "$subst" "$seeded" || return
    baseline "$name" "$@" || return
    pending_file=$file pending_backup=$(mktemp "$work/backup.XXXXXX")
    cp "$file" "$pending_backup"
    cp "$seeded" "$file"
    if $lean && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build with the bug, so lake build catches it, not the check"
    else
        check "$name" "$seeded.log" "$@"
    fi
    restore_pending
    # verify.sh builds molintmodel too, so a bug seeded in proof/ for it is
    # in the model until it is built again, and the next check would run it.
    if { $lean || [[ $file == proof/* ]]; } && ! rebuild_lean; then
        echo "BROKEN $name: the Lean model doesn't build once $file is restored"
    fi
}

rebuild_lean() { (cd proof && lake build molintmodel >/dev/null 2>&1); }

# restore_pending puts back the file a control edits in place. The trap runs it
# when the script stops, so an interrupted run leaves no bug seeded.
pending_file= pending_backup=
restore_pending() {
    if [ -n "$pending_file" ]; then
        cp "$pending_backup" "$pending_file"
        pending_file= pending_backup=
    fi
}
cleanup() {
    restore_pending
    if [ -n "$work" ] && [ -d "$work" ]; then
        rm -r -- "$work"
    fi
}
trap cleanup EXIT
trap 'kill $(jobs -p) 2>/dev/null; wait; cleanup; exit 130' INT TERM

leandiff=(go test -tags leanmodel -count=1 -run TestPairingAgreesWithLean ./internal)
lsdiff=(go test -tags leanmodel -count=1 -run TestLocalStoreAgreesWithLean ./internal)
memdiff=(go test -tags leanmodel -count=1 -run TestMemoryPairingAgreesWithLean ./internal)
rzescape=(go test -tags leanmodel -count=1 -run TestResultZeroEscapeAgreesWithLean ./internal)

controls() {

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
    's/if b == target && from < at \{/if b == target \&\& from > at {/' \
    "${rzescape[@]}"
# Issue #62: a variable declared in a loop is made again each round, so an
# escape of an earlier round is not before the store.
control "an escape of an earlier round counts as before the store" internal/flow/escape.go \
    's/return b == a\.Block\(\) && from < i && i < to/return b == nil \&\& from < i \&\& i < to/' \
    "${rzescape[@]}"
# In a loop with no condition, or a goto back over the declaration, a φ-node
# at the top of the block that makes r takes the address of the round
# before: an escape before the allocation in its own block.
control "an escape before the allocation in the block of the store counts as before the store" internal/flow/escape.go \
    's/if !allocIn\(b, from, at\) \{/if true {/' \
    "${rzescape[@]}"
control "an escape before the allocation in its block reaches the stores of other blocks" internal/flow/escape.go \
    's/if allocIn\(b, from, len\(b\.Instrs\)\) \{/if false {/' \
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
# The return store: a return is judged on the value it stores.
retstorediff=(go test -tags leanmodel -count=1 -run TestReturnStoreAgreesWithLean ./internal)

control "a return is judged on the value it loads, not the one it stores" internal/flow/return.go \
    's/return in\.Val/return v/' \
    "${retstorediff[@]}"
control --lean "the Lean rule reports a stored value from outside" proof/Molint/ReturnStore/Rule.lean \
    's/prog\.stored == \.nilC/prog.stored != .lit/' \
    "${retstorediff[@]}"

# The rule over loads and stores (proof/Molint/Memory). Each bug is a slip in
# the walks of internal/flow/pair.go and store.go, and the differential test
# must see it on some generated function, either as a verdict that differs
# from the Lean port or as a program that passes Prog.wf and is not exact.
control "a store into the earlier variable counts before the walk has passed its load" internal/flow/pair.go \
    's/if s\.passed && !s\.eok \{/if !s.eok {/' \
    "${memdiff[@]}"
control "the walk never passes the earlier load" internal/flow/pair.go \
    's/s\.passed = true/s.passed = false/' \
    "${memdiff[@]}"
control "a path that enters the φ's block brings nothing" internal/flow/pair.go \
    's/\tif entry \{/\tif entry \&\& false {/' \
    "${memdiff[@]}"
control "a store does not end the walk back from a load along an edge" internal/flow/pair.go \
    's/(out = append\(out, d\))\n\t\t\treturn\n(\t\t\}\n\t\tif b == blk)/$1\n$2/' \
    "${memdiff[@]}"
control "the load that comes first is walked as the later one too" internal/flow/pair.go \
    's/if !pairLoadBefore\(pl, gl\) && pairStoresFrom\(pa, pl, ga, gl, judge\) \{/if pairStoresFrom(pa, pl, ga, gl, judge) {/' \
    "${memdiff[@]}"
control "only one order of two loads is walked" internal/flow/pair.go \
    's/return !pairLoadBefore\(gl, pl\) && pairStoresFrom\(/return false \&\& pairStoresFrom(/' \
    "${memdiff[@]}"
control "a φ takes the stores of a load that its block does not dominate" internal/flow/pair.go \
    's/al != nil && blk\.Dominates\(load\.Block\(\)\)/al != nil/' \
    "${memdiff[@]}"
control "a variable that is not followed is followed" internal/flow/pair.go \
    's/if !ok \|\| !t\.followed\(a\) \{/if !ok {/' \
    "${memdiff[@]}"
control "the allocation is no store of the zero value" internal/flow/store.go \
    's/if in == a \{/if in == a \&\& false {/' \
    "${memdiff[@]}"

# Issue #61: a load stored back in a loop brings the pair of loads back.
control "a pair of loads already walked is walked again" internal/flow/pair.go \
    's/\t\t\tif seen\[key\] \{\n\t\t\t\treturn false/\t\t\tif false \&\& seen[key] {\n\t\t\t\treturn false/' \
    "${memdiff[@]}"

control --lean "the Lean memory port counts a store into the earlier variable before its load" proof/Molint/Memory/Rule.lean \
    's/if s1\.passed && s1\.ed\.isNone && prog\.stores ea ⟨b, i⟩/if s1.ed.isNone \&\& prog.stores ea ⟨b, i⟩/' \
    "${memdiff[@]}"
control --lean "the Lean memory port drops the path that enters the φ's block" proof/Molint/Memory/Rule.lean \
    's/  if r\.2\.2 then\n    match \(prog\.preds blk\)\[k\]\?/  if false then\n    match (prog.preds blk)[k]?/' \
    "${memdiff[@]}"
control --lean "the Lean memory port walks one order of two loads" proof/Molint/Memory/Rule.lean \
    's/else if !prog\.loadBefore gl pl then/else if false then/' \
    "${memdiff[@]}"
control --lean "the Lean memory port walks the load that comes first as the later one too" proof/Molint/Memory/Rule.lean \
    's/let r1 := if !prog\.loadBefore pl gl then prog\.storesFrom \.u \.s pl gl judge ks else \(false, ks\)/let r1 := prog.storesFrom .u .s pl gl judge ks/' \
    "${memdiff[@]}"
control --lean "the Lean memory port steps a pointer load that the φ's block does not dominate" proof/Molint/Memory/Rule.lean \
    's/if prog\.fu && prog\.dominates blk b then/if prog.fu then/' \
    "${memdiff[@]}"
control --lean "the Lean memory port steps a second-result load that the φ's block does not dominate" proof/Molint/Memory/Rule.lean \
    's/if prog\.fs && prog\.dominates blk b then/if prog.fs then/' \
    "${memdiff[@]}"
control --lean "the Lean memory port follows a pointer variable that is not followed" proof/Molint/Memory/Rule.lean \
    's/\| \.load b i => if prog\.fu then some ⟨b, i⟩ else none/| .load b i => some ⟨b, i⟩/' \
    "${memdiff[@]}"
control --lean "the Lean memory port runs out of depth" proof/Molint/Memory/Rule.lean \
    's/  4 \* \(prog\.n \+ 3 \+ prog\.size\) \* \(prog\.n \+ 3 \+ prog\.size\) \+ 8/  2/' \
    "${memdiff[@]}"
control --lean "the Lean model answers that every memory program is well-formed" proof/Molint/Memory/Json.lean \
    's/\("wf", toJson prog\.wf\)/("wf", toJson true)/' \
    "${memdiff[@]}"

# The generator must keep making each shape the test names. A floor that
# nothing can fail proves nothing, so each seeded generator is held to it.
control "the generator writes no restore, so no two loads have neither dominating" internal/pair_mem_lean_gen_test.go \
    's/w\.restore = r\.IntN\(6\)/w.restore = 0/' \
    "${memdiff[@]}"
control "the generator writes no store of a temporary" internal/pair_mem_lean_gen_test.go \
    's/w\.store = r\.IntN\(10\)/w.store = 0/' \
    "${memdiff[@]}"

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
# Every generated function is well-formed, a variable declared in a loop
# too, so the test sees an answer of false only.
control --lean "the Lean model answers that no program of the escape rule is well-formed" proof/Main.lean \
    's/\("wf", toJson prog\.wf\),\n    \("reported"/("wf", toJson false),\n    ("reported"/' \
    "${rzescape[@]}"
control --lean "the Lean port counts an escape of an earlier round as before the store" proof/Molint/ResultZeroEscape/Rule.lean \
    's/\(List\.range m\)\.all fun k => decide \(k < j\) \|\| prog\.opAt \(b, k\) != \.alloc/true/' \
    "${rzescape[@]}"
control --lean "the Lean port counts an escape before the allocation in the block of the store" proof/Molint/ResultZeroEscape/Rule.lean \
    's/\(e\.1 == b && decide \(e\.2 < i\) && prog\.noAlloc b \(e\.2 \+ 1\) i\)/(e.1 == b \&\& decide (e.2 < i))/' \
    "${rzescape[@]}"
control --lean "the Lean port lets an escape before the allocation reach other blocks" proof/Molint/ResultZeroEscape/Rule.lean \
    's/\|\| \(prog\.noAlloc e\.1 \(e\.2 \+ 1\) \(prog\.len e\.1\) && /|| (/' \
    "${rzescape[@]}"

# What no theorem and no differential test covers, on generated functions
# (internal/property_test.go).
property=(go test -count=1 -run '^TestProperty' ./internal)
control "a check right before a loop is lost, as before #79" internal/nilcheck/nilcheck.go \
    's/if b\.Dominates\(p\) \{/if false {/' \
    "${property[@]}"
control "one way into a block is taken for all of them" internal/nilcheck/nilcheck.go \
    's/\t\tif in != nil \{\n\t\t\treturn nil\n\t\t\}\n//' \
    "${property[@]}"
control "a comparison is read the other way round" internal/nilcheck/nilcheck.go \
    's/if \(cmp\.Op == token\.EQL\) == \(to == from\.Succs\[0\]\) \{/if (cmp.Op == token.EQL) != (to == from.Succs[0]) {/' \
    "${property[@]}"
control "a comparison with nil on the left is not read" internal/nilcheck/nilcheck.go \
    's/ && \(cmp\.Y != v \|\| !isNil\(cmp\.X\)\) \{/ {/' \
    "${property[@]}"
control "the memo keeps an answer that rests on a cycle" internal/flow/tracer.go \
    's/if bad \|\| t\.assumed == before \{/if bad || t.assumed == before || true {/' \
    go test -count=1 -run '^TestPropertyTracerMemo$' ./internal -rapid.checks=20000
control "wrap-nil judges its value with no point" internal/wrapnil.go \
    's/nils\.Is\(cc\.Args\[0\], at\) \{\n\t\t\tmsg/nils.Is(cc.Args[0]) {\n\t\t\tmsg/' \
    "${property[@]}"
control "field-nil-store judges its value with no point" internal/fieldnil.go \
    's/nils\.Is\(in\.Val, at\)/nils.Is(in.Val)/; s/at := flow\.SiteAt\(b\)/_ = flow.SiteAt(b)/' \
    "${property[@]}"
control "unwrap-nil judges its value with no point" internal/unwrapnil.go \
    's/nils\.Is\(cc\.Args\[1\], flow\.SiteAt\(call\.Block\(\)\)\)/nils.Is(cc.Args[1])/' \
    "${property[@]}"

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
control "a hold of the address is no escape in the rule" proof/Molint/ResultZeroEscape/Model.lean \
    's/(def Op\.escapes : Op → Bool\n  \| \.hold => )true/${1}false/' \
    ./proof/verify.sh
control "the rule runs out of rounds" proof/Molint/ResultZeroEscape/Model.lean \
    's/close prog\.n step \(prog\.n \+ 1\) \(closeStep prog\.n step init\)/close prog.n step 1 (closeStep prog.n step init)/' \
    ./proof/verify.sh
control "the rule takes a call that passes the address for a read" proof/Molint/ResultZeroEscape/Rule.lean \
    's/prog\.slotsWhere \(· == \.read\)/prog.slotsWhere fun o => o == .read || o == .pass/' \
    ./proof/verify.sh
control "the rule counts an escape of an earlier round as before the store, so a silence theorem breaks" proof/Molint/ResultZeroEscape/Rule.lean \
    's/\(List\.range m\)\.all fun k => decide \(k < j\) \|\| prog\.opAt \(b, k\) != \.alloc/true/' \
    ./proof/verify.sh
control "a proof of the escape rule skips the kernel's check" proof/Molint/ResultZeroEscape/Counter.lean \
    's/\nnamespace Molint\.ResultZeroEscape\n/\nset_option debug.skipKernelTC true\n\nnamespace Molint.ResultZeroEscape\n/' \
    ./proof/verify.sh
control "a proof file of the escape rule is not imported" proof/Molint.lean \
    's/import Molint\.ResultZeroEscape\.Counter\n//' \
    ./proof/verify.sh
# The proofs of proof/Molint/Memory. Each bug builds, and breaks a theorem.
control "the rule reads the first store of a block, not the last, so a store no longer kills the zero" proof/Molint/Memory/Rule.lean \
    's/\(\(List\.range end_\)\.reverse\)\.find\?/(List.range end_).find?/' \
    ./proof/verify.sh
control "the rule follows a pointer variable that is not followed, so a silence theorem breaks" proof/Molint/Memory/Rule.lean \
    's/\| \.load b i => if prog\.fu then some ⟨b, i⟩ else none/| .load b i => some ⟨b, i⟩/' \
    ./proof/verify.sh
control "well-formedness drops the dead-check clause, so its counterexample is well-formed" proof/Molint/Memory/Wf.lean \
    's/\("deadCheck", prog\.deadOk\)/("deadCheck", true)/' \
    ./proof/verify.sh
control "well-formedness drops the clause on a φ after a store" proof/Molint/Memory/Wf.lean \
    's/\("phiAfterStore", prog\.phiAfterStoreOk\)/("phiAfterStore", true)/' \
    ./proof/verify.sh
control "a search that finds no run proves nothing, and the search proof sees it" proof/Molint/Memory/Brute.lean \
    's/if \(\(prog\.edges c\)\[k\]\?\.map Edge\.pred\) == some \(here path\) then some ⟨c, k⟩ else none/if false then some ⟨c, k⟩ else none/' \
    ./proof/verify.sh
control "a memory proof skips the kernel's check" proof/Molint/Memory/Counter.lean \
    's/\nnamespace Molint\.Memory\n/\nset_option debug.skipKernelTC true\n\nnamespace Molint.Memory\n/' \
    ./proof/verify.sh
control "a memory proof file is not imported" proof/Molint.lean \
    's/import Molint\.Memory\.Silent\n//' \
    ./proof/verify.sh
# The nil value rule. internal/flow/tracer.go is the rule, and the test holds
# it to proof/Molint/NilValue on generated functions.
nvdiff=(go test -tags leanmodel -count=1 -run TestNilValueAgreesWithLean ./internal)

control "a φ is not followed" internal/flow/tracer.go \
    's/for i, e := range phi\.Edges \{/for i, e := range phi.Edges[:0] {/' \
    "${nvdiff[@]}"
control "a cycle back to a φ is taken as bad" internal/flow/tracer.go \
    's/t\.assumed\+\+\n\t\treturn false/t.assumed++\n\t\treturn true/' \
    "${nvdiff[@]}"
control "a check that the value is not nil is ignored" internal/flow/tracer.go \
    's/case nilcheck\.NonNil:\n\t\t\t\treturn false\n/case nilcheck.NonNil:\n/' \
    "${nvdiff[@]}"
control "a check that the value is nil is ignored" internal/flow/tracer.go \
    's/nilSeen = true/nilSeen = false/' \
    "${nvdiff[@]}"
control "an answer found not bad is kept after a cycle was assumed" internal/flow/tracer.go \
    's/if bad \|\| t\.assumed == before \{/if bad || t.assumed >= before {/' \
    "${nvdiff[@]}"
control "an edge is judged at the end of the block it comes from, not on the edge" internal/flow/tracer.go \
    's/t\.Is\(e, siteEdge\(b\.Preds\[i\], b\)\)/t.Is(e, SiteAt(b.Preds[i]))/' \
    "${nvdiff[@]}"

# Issue #61: a load stored back in a loop reaches itself through its
# stores. The fixtures of testdata/src/returnnilpair and returnnil hold it.
analyzer=(go test -count=1 -run 'TestAnalyzer$' .)
control "a load met again through its stores is judged again" internal/flow/tracer.go \
    's/\tif t\.loading\[key\] \{\n\t\tt\.assumed\+\+\n\t\treturn false\n\t\}\n//' \
    "${analyzer[@]}"
control "an answer found not bad is kept after a cycle back to a load was assumed" internal/flow/tracer.go \
    's/(if t\.loading\[key\] \{\n)\t\tt\.assumed\+\+\n/$1/' \
    "${analyzer[@]}"

# result-zero runs the same tracer with the zero mo.Result in place of nil.
# The test holds checkResultZero to the same model.
rzdiff=(go test -tags leanmodel -count=1 -run TestResultZeroAgreesWithLean ./internal)

control "result-zero does not read the zero mo.Result" internal/resultzero.go \
    's/m == typeutil\.Result && c\.Value == nil/m == typeutil.Result && c.Value != nil/' \
    "${rzdiff[@]}"
control "result-zero does not read the checks at a use" internal/resultzero.go \
    's/zeros\.Is\(v, at\)/zeros.Is(v)/' \
    "${rzdiff[@]}"

control --lean "the Lean port takes a cycle back to a φ as bad" proof/Molint/NilValue/Rule.lean \
    's/if id ∈ vis then false/if id ∈ vis then true/' \
    "${nvdiff[@]}"
control --lean "the Lean port ignores a check that the value is not bad" proof/Molint/NilValue/Rule.lean \
    's/\| \.notBad => false/| .notBad => true/' \
    "${nvdiff[@]}"
control --lean "the Lean port does not count a check that a built value is bad" proof/Molint/NilValue/Rule.lean \
    's/\| \.isBad => true/| .isBad => v != .built/' \
    "${nvdiff[@]}"
control --lean "the Lean port runs out of depth" proof/Molint/NilValue/Rule.lean \
    's/def Prog\.fuel \(prog : Prog\) : Nat := prog\.phis\.length \+ 2/def Prog.fuel (prog : Prog) : Nat := 2/' \
    "${nvdiff[@]}"
control --lean "the Lean model counts a check on a φ as one that can pass" proof/Molint/NilValue/Model.lean \
    's/\| \.phi j => bad\.contains j/| .phi _ => true/' \
    "${nvdiff[@]}"
control --lean "the Lean model answers that every program is well-formed" proof/Molint/NilValue/Json.lean \
    's/toJson prog\.wf/toJson true/' \
    "${nvdiff[@]}"

# The proofs. Each bug builds the model but breaks a theorem, which
# verify.sh must see.
control "the rule counts a built value as bad" proof/Molint/NilValue/Rule.lean \
    's/\| \.built => false\n      \| \.out => false/| .built => true\n      | .out => false/' \
    ./proof/verify.sh
control "well-formedness drops the dead-check clause of the use" proof/Molint/NilValue/Model.lean \
    's/\n  && prog\.retV\.deadFree bad prog\.retCheck//' \
    ./proof/verify.sh

# The soundness proof of proof/Molint/Memory (`Prog.reports_sound`). Each bug
# builds the model and breaks a lemma of the proof.
control "well-formedness drops the clause that every store takes a constant, so the proof of soundness breaks" proof/Molint/Memory/Wf.lean \
    's/\("constOps", prog\.constOpsOk\)/("constOps", true)/' \
    ./proof/verify.sh
control "well-formedness asks a φ to reach its use, not to dominate it, so the proof of soundness breaks" proof/Molint/Memory/Wf.lean \
    's/\| \.phi z => prog\.hasU z && prog\.dominates z b0/| .phi z => prog.hasU z \&\& prog.reaches z b0/' \
    ./proof/verify.sh
control "the rule lets a pointer that is checked not nil go on, so the proof of soundness breaks" proof/Molint/Memory/Rule.lean \
    's/\| \.notNil => \(a, true\)/| .notNil => (a, false)/' \
    ./proof/verify.sh

# The oracle: the run semantics held to real executions of generated
# programs (proof/Molint/*/Runs.lean, internal/oracle_*_lean_test.go, and the
# runtime internal/leanmodel/rt). A bug in a run semantics builds molintmodel,
# since only the theorems about the rule read it, and the oracle must see it as
# a value that a real run hands back and the model does not list, or the other
# way round.
rsorc=(go test -tags leanmodel -count=1 -run TestReturnStoreMatchesRuns ./internal)
pairorc=(go test -tags leanmodel -count=1 -run TestPairingMatchesRuns ./internal)
memorc=(go test -tags leanmodel -count=1 -run TestMemoryPairingMatchesRuns ./internal)
nvorc=(go test -tags leanmodel -count=1 -run 'TestNilValueMatchesRuns|TestResultZeroMatchesRuns' ./internal)

control --lean "the oracle's return store never returns a nil that a deferred literal took from outside" proof/Molint/ReturnStore/Run.lean \
    's/\| \.setsOut, _ => \[\.nilOut, \.nonNil\]/| .setsOut, _ => [.nonNil]/' \
    "${rsorc[@]}"
control --lean "the oracle's return store runs the deferred literals in reverse" proof/Molint/ReturnStore/Run.lean \
    's/\| e :: es, v => \(e\.apply v\)\.flatMap \(applyAll es\)/| e :: es, v => (applyAll es v).flatMap e.apply/' \
    "${rsorc[@]}"
control --lean "the oracle's pairing run is stopped by a nil check on a value from outside" proof/Molint/Pairing/Run.lean \
    's/\| \.isNil, \.unknown => some \.nilChecked/| .isNil, .unknown => Option.none/' \
    "${pairorc[@]}"
control --lean "the oracle's pairing run takes a second result from outside for good" proof/Molint/Pairing/Run.lean \
    's/(def evalS[^\n]*\n  \| _, \.bad => some \.bad\n  \| _, \.good => some \.good\n  \| _, \.out => )some \.unknown/${1}some .good/' \
    "${pairorc[@]}"
control --lean "the oracle's pairing search has a budget short by three" proof/Main.lean \
    's/prog\.runs cost budget fuel/prog.runs cost (budget - 3) fuel/' \
    "${pairorc[@]}"
control --lean "the oracle's memory run starts a bare second result good" proof/Molint/Memory/Run.lean \
    's/\| \.allocS true :: _ => some \.bad/| .allocS true :: _ => some .good/' \
    "${memorc[@]}"
control --lean "the oracle's memory run reads the store before the last one" proof/Molint/Memory/Run.lean \
    's/\| \.storeU op chk :: rest => \(prog\.evalP rest op\)\.bind chk\.apply/| .storeU _ _ :: rest => prog.memU rest/' \
    "${memorc[@]}"

# A bug in the search itself, or in the statement that ties it to the runs,
# breaks a theorem, which verify.sh must see.
control "the walk never says it was cut, so a long run is missed in silence" proof/Molint/Oracle/Walk.lean \
    's/\(\(rec path \+\+ \(sub\.map Prod\.fst\)\.flatten\)\.eraseDups, sub\.any Prod\.snd\)/((rec path ++ (sub.map Prod.fst).flatten).eraseDups, false)/' \
    ./proof/verify.sh
control "the walk lists what its runs give and not the run it stands on" proof/Molint/Oracle/Walk.lean \
    's/\(\(rec path \+\+ \(sub\.map Prod\.fst\)\.flatten\)\.eraseDups, sub\.any Prod\.snd\)/(((sub.map Prod.fst).flatten).eraseDups, sub.any Prod.snd)/' \
    ./proof/verify.sh
control "the search follows a visit that is over the budget" proof/Molint/Oracle/Runs.lean \
    's/\.filter fun v => decide \(spent blk cost \(v :: path\) ≤ budget\)/.filter fun v => true/' \
    ./proof/verify.sh
control "the values of the return store leave out the deferred literals" proof/Molint/ReturnStore/Runs.lean \
    's/prog\.stored\.vals\.flatMap \(applyAll prog\.deferred\)/prog.stored.vals/' \
    ./proof/verify.sh

# The harness: the runtime and the code that makes a generated function
# ready to run. Each bug builds, and changes what a real run hands back.
control "the exploration tries no other choice than the first" internal/leanmodel/rt/rt.go \
    's/for i := len\(script\); i < len\(r\.taken\); i\+\+ \{/for i := len(r.taken); i < len(r.taken); i++ {/' \
    "${nvorc[@]}"
control "a call past the budget is free for three more" internal/leanmodel/rt/rt.go \
    's/if r\.calls > r\.limit \{/if r.calls > r.limit+3 {/' \
    "${nvorc[@]}"
control "a bad pointer from outside is not noted" internal/leanmodel/rt/rt.go \
    's/case Ptr:\n\t\tr\.taintP = true/case Ptr:\n\t\tr.taintP = false/' \
    "${nvorc[@]}"
control "a return is recorded on the line before it" internal/oracle_lean_test.go \
    's/line := fset\.Position\(r\.Pos\(\)\)\.Line - 2/line := fset.Position(r.Pos()).Line - 1/' \
    "${pairorc[@]}"
control "a bare return is not recorded" internal/oracle_lean_test.go \
    's/fmt\.Sprintf\("%s\(%d, %s\); ", rec, line, strings\.Join\(names, ", "\)\)/""/' \
    "${memorc[@]}"
control "a branch on a value is taken for a choice" internal/oracle_family_lean_test.go \
    's/\t\t\t\t\tinfo\.checked = true/\t\t\t\t\tinfo.checked = false/' \
    "${pairorc[@]}"
control "the recorder of the return store runs before the deferred literals" internal/oracle_returnstore_lean_test.go \
    's/return strings\.Replace\(src, open, open\+fmt\.Sprintf\("\\tdefer func\(\) \{ rt\.Observe\(%d, p == nil, false\) \}\(\)\\n", leanReturnStoreOracleLine\), 1\)/return strings.Replace(src, "\\treturn ", fmt.Sprintf("\\tdefer func() { rt.Observe(%d, p == nil, false) }()\\n\\treturn ", leanReturnStoreOracleLine), 1)/' \
    "${rsorc[@]}"

# The oracle of the local store rule (TestLocalStoreMatchesRuns). The run
# semantics of proof/Molint/LocalStore/{Run,Runs}.lean, held to real execution
# of the generated functions.
lsoracle=(go test -tags leanmodel -count=1 -run TestLocalStoreMatchesRuns ./internal)

control --lean "the Lean run semantics: code that only reads the variable sets it to nil" proof/Molint/LocalStore/Run.lean \
    's/\| \.keeps, v => v/| .keeps, _ => .nilC/' \
    "${lsoracle[@]}"
control --lean "the Lean run semantics: a check is applied to the value the variable held, not to the stored operand" proof/Molint/LocalStore/Run.lean \
    's/\| \.store op chk, _ => chk\.apply op\.val/| .store op chk, v => chk.apply v/' \
    "${lsoracle[@]}"
control --lean "the Lean run semantics: a block is entered from its first predecessor only" proof/Molint/LocalStore/Runs.lean \
    's/\(prog\.preds c\)\.contains b/(prog.preds c).head? == some b/' \
    "${lsoracle[@]}"
control "the Lean listing's walk takes a block that is not entered from the one the run stands in" proof/Molint/LocalStore/Runs.lean \
    's/\(prog\.preds c\)\.contains b/!(prog.preds c).contains b/' \
    ./proof/verify.sh
control "the Lean listing counts a block with no cost as one call, so the budget theorem breaks" proof/Molint/LocalStore/Runs.lean \
    's/cost\.getD b 0\)\.sum/cost.getD b 1).sum/' \
    ./proof/verify.sh
control "the oracle records a named result at the return, before its deferred calls" internal/oracle_lean_test.go \
    's/late := fl\.late && len\(names\) > 0/late := fl.late \&\& len(names) > 99/' \
    "${lsoracle[@]}"
control "the runtime takes a pointer from outside for a constant" internal/leanmodel/rt/rt.go \
    's/case Ptr:\n\t\tr\.taintP = true/case Ptr:/' \
    "${lsoracle[@]}"
control "the runtime does not count a call's result from outside against the budget" internal/leanmodel/rt/rt.go \
    's/func Out\(k Kind\) bool \{ return cur\.choose\(true, k\) \}/func Out(k Kind) bool { return cur.choose(false, k) }/' \
    "${lsoracle[@]}"
control "the generated program's keep does not store" internal/oracle_localstore_lean_test.go \
    's/func keep\(pp \*\*T\) \{ \*pp = f\(\) \}/func keep(pp **T) {}/' \
    "${lsoracle[@]}"
control "the generator writes no literal that stores into the variable on a condition, so the floor fails" internal/localstore_lean_gen_test.go \
    's/switch g\.r\.IntN\(4\) \{\n\tcase 0:\n\t\treturn fmt\.Sprintf\("if p == nil/switch g.r.IntN(4) + 4 {\n\tcase 0:\n\t\treturn fmt.Sprintf("if p == nil/' \
    "${lsoracle[@]}"

# The oracle of result-zero after the address escapes
# (TestResultZeroEscapeMatchesRuns). The run semantics of
# proof/Molint/ResultZeroEscape/{Run,Runs}.lean held to real execution of a
# rewrite of the generated functions, and the harness that makes it.
rzorc=(go test -tags leanmodel -count=1 -run TestResultZeroEscapeMatchesRuns ./internal)
rzruns=proof/Molint/ResultZeroEscape/Runs.lean

control --lean "the Lean run semantics: code that runs may write r before the address is out" $rzruns \
    's/\(if s\.out then/(if true then/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: a store forgets that the address was out" $rzruns \
    's/\[⟨s\.out, z, some sl, s\.out, true⟩\]/[⟨s.out, z, some sl, false, true⟩]/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: code that runs leaves the store quiet" $rzruns \
    's/\{ s with quiet := false \} ::/{ s with quiet := s.quiet } ::/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: a call that takes the address cannot write through it" $rzruns \
    's/\n      \[true, false\]\.map fun z => \{ s with out := true, zero := z[^\n]*/\n      []/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: a use of the address that runs no code leaves it in" $rzruns \
    's/\| \.hold, s => \[\{ s with out := true \}\]/| .hold, s => [s]/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: an allocation keeps what was there" $rzruns \
    's/\| \.alloc, _ => \[St\.init\]/| .alloc, s => [s]/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: the end of a block goes to its first successor only" $rzruns \
    's/\(prog\.succs p\.1\)\.map fun c => \(c, 0\)/((prog.succs p.1).take 1).map fun c => (c, 0)/' \
    "${rzorc[@]}"
control --lean "the Lean search lets a run make one choice more than the budget" $rzruns \
    's/if k \+ costAt cost p ≤ budget then/if k ≤ budget then/' \
    "${rzorc[@]}"
control --lean "the Lean listing swaps whether the address was out with whether code ran" $rzruns \
    's/some \(p, s\.zero, s\.src, s\.srcOut, s\.quiet\)/some (p, s.zero, s.src, s.quiet, s.srcOut)/' \
    "${rzorc[@]}"
control --lean "the Lean run semantics: a run starts with code run" proof/Molint/ResultZeroEscape/Run.lean \
    's/def St\.init : St := ⟨false, true, none, false, true⟩/def St.init : St := ⟨false, true, none, false, false⟩/' \
    "${rzorc[@]}"
control "the Lean listing: the end of a block is a slot past it" $rzruns \
    's/else if p\.2 = prog\.len p\.1 then/else if p.2 ≤ prog.len p.1 then/' \
    ./proof/verify.sh
control "the Lean listing: code that runs writes only the zero" $rzruns \
    's/\[true, false\]\.map fun z => \{ s with zero := z, src := none, quiet := false \}/[true].map fun z => { s with zero := z, src := none, quiet := false }/' \
    ./proof/verify.sh
control "the harness: a store is recorded on the line before it" internal/leanmodel/rt/rt.go \
    's/line\(2\)-r\.base, out, true/line(2)-r.base-1, out, true/' \
    "${rzorc[@]}"
control "the harness: a read is recorded on the line after it" internal/leanmodel/rt/rt.go \
    's/Read\{Line: line\(2\) - r\.base,/Read{Line: line(2) - r.base + 1,/' \
    "${rzorc[@]}"
control "the harness: code that ran does not end a quiet stretch" internal/leanmodel/rt/rt.go \
    's/func Code\(\) \{ cur\.quiet = false \}/func Code() { cur.quiet = true }/' \
    "${rzorc[@]}"
control "the harness: a write by code leaves the store as its source" internal/leanmodel/rt/rt.go \
    's/func Wrote\(\) \{ cur\.src = 0 \}/func Wrote() {}/' \
    "${rzorc[@]}"
control "the harness: a call that makes no choice is free" internal/leanmodel/rt/rt.go \
    's/(func Tick\(\) \{\n\tr := cur\n)\tr\.calls\+\+\n/$1/' \
    "${rzorc[@]}"
control "the harness: an allocation keeps the address that was out" internal/leanmodel/rt/rt.go \
    's/r\.src, r\.srcOut, r\.quiet = 0, false, true/r.src = 0/' \
    "${rzorc[@]}"
control "the generated holder writes only the zero" internal/resultzero_escape_lean_gen_test.go \
    's/holderVal = mo\.Ok\(1\)/holderVal = mo.Result[int]{}/' \
    "${rzorc[@]}"
control "the generated sink does not keep the address it is given" internal/resultzero_escape_lean_gen_test.go \
    's/\tholder\.p = p\n/\t_ = p\n/' \
    "${rzorc[@]}"
control "the generated allocation does not take the address back from the holder" internal/resultzero_escape_lean_gen_test.go \
    's/\tholder = holderT\{\}\n\trt\.Alloc\(\)/\trt.Alloc()/' \
    "${rzorc[@]}"
control "the generated store does not say whether the address was out" internal/resultzero_escape_lean_gen_test.go \
    's/"r = mo\.Result\[int\]\{\}; rt\.Store\(out\(\)\)"/"r = mo.Result[int]{}; rt.Store(false)"/' \
    "${rzorc[@]}"
control "the generated text of a read does not record it" internal/resultzero_escape_lean_gen_test.go \
    's/"read":        "consume\(rt\.Seen\(r\)\)"/"read":        "consume(r)"/' \
    "${rzorc[@]}"
control "the generated text of the oracle has a line fewer than its source" internal/resultzero_escape_lean_gen_test.go \
    's/(var leanEscapeStarSteps.*?"mapop":\s*"m\[n\] = n)\\n(_ = m\[n\]")/$1; $2/s' \
    "${rzorc[@]}"
control "the generated text of a continue has no statement in its arm, so the branch has no slot" internal/resultzero_escape_lean_gen_test.go \
    's/\{\\nn\+\+\\ncontinue\\n\}/{\\ncontinue\\n}/' \
    "${rzorc[@]}"
control "the oracle counts a store that code ran since as read" internal/oracle_resultzero_escape_lean_test.go \
    's/rd\.Zero && rd\.Src == line && rd\.SrcOut && rd\.Quiet/rd.Zero \&\& rd.Src == line \&\& rd.SrcOut/' \
    "${rzorc[@]}"
control "the extractor does not charge a branch" internal/resultzero_escape_lean_test.go \
    's/if branch \|\| op == "call" \|\| op == "pass" \{/if op == "call" || op == "pass" {/' \
    "${rzorc[@]}"
control "the extractor does not charge a call that takes the address" internal/resultzero_escape_lean_test.go \
    's/if branch \|\| op == "call" \|\| op == "pass" \{/if branch || op == "call" {/' \
    "${rzorc[@]}"
control "the extractor puts the read of a named result at the line of the function" internal/resultzero_escape_lean_test.go \
    's/if last := b\.Instrs\[len\(b\.Instrs\)-1\]; last\.Pos\(\)\.IsValid\(\) \{/if last := b.Instrs[len(b.Instrs)-1]; false \&\& last.Pos().IsValid() {/' \
    "${rzorc[@]}"
control "the generator draws no map operation, so the floor of its kind fails" internal/resultzero_escape_lean_gen_test.go \
    's/\{"mapop", 1\}/{"mapop", 0}/' \
    "${rzorc[@]}"
}

# Count the controls this run takes, so that each line can say how far it is.
counting=true
controls
total=$ran
place=0 ran=0 counting=false
controls
while [ ${#running[@]} -gt 0 ]; do
    print_finished
    sleep 0.2
done
wait

# The proofs were rebuilt with each bug above. Leave molintmodel built from
# the real files.
rebuild_lean

echo
echo "== ran $total of $place controls (shard $shard), in file order"
missed=0
for ((p = 1; p <= place; p++)); do
    [ -f "$work/$p" ] || continue
    while IFS= read -r line; do
        printf '%s  %s\n' "$(colored "${line%% *}")" "${line#* }"
    done <"$work/$p"
    if grep -qv '^caught ' "$work/$p"; then
        missed=$((missed + 1))
    fi
done
if [ "$missed" -ne 0 ]; then
    echo "$missed of $total controls not caught"
    exit 1
fi
echo "all $total controls caught"
