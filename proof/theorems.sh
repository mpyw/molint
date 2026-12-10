#!/usr/bin/env bash
# Prints a #print axioms line for every theorem under Molint/, at any
# depth, so verify.sh can check that Axioms.lean leaves none out. A file may
# hold no theorem, as Core/Outcome.lean does. A theorem declared in a form
# this script can't list (an attribute, protected, indented) fails the run,
# so no theorem can skip the axiom check.

set -euo pipefail
cd "$(dirname "$0")"

body="(private )?theorem [A-Za-z_0-9'.]+"
strict="^$body"
loose="^[[:space:]]*(@\[[^]]*\][[:space:]]*)?((private|protected|noncomputable|nonrec)[[:space:]]+)*theorem[[:space:]]"

find Molint -name '*.lean' | sort | while read -r f; do
    if grep -nE "$loose" "$f" | grep -vE "^[0-9]+:$body"; then
        echo "theorems.sh: $f declares a theorem in a form this script can't list; write it as 'theorem name' at the start of a line" >&2
        exit 1
    fi
    ns=$(grep -m1 -oE '^namespace [A-Za-z.]+' "$f" | cut -d' ' -f2 || true)
    { grep -oE "$strict" "$f" || true; } | awk -v ns="$ns" '$1 == "theorem" {print "#print axioms " ns "." $2}'
done | sort
