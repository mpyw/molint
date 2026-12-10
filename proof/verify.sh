#!/usr/bin/env bash
# Builds the proofs, and fails when a theorem rests on an axiom beyond
# Lean's standard three, such as sorryAx. Before that, it fails on a file
# under Molint/ that Molint.lean doesn't import, which lake
# never builds, and on the escape hatches below, in every Lean file,
# Main.lean included, since molintmodel is built from it.

set -euo pipefail
cd "$(dirname "$0")"

status=0
# Prints a Lean file with its comments and string contents blanked, and
# its lines kept, so prose may name what the check below bans.
code_of() {
    perl -0777 -ne '
        my ($out, $depth, $i, $n) = ("", 0, 0, length);
        while ($i < $n) {
            my $two = substr($_, $i, 2);
            my $c = substr($_, $i, 1);
            if ($depth == 0 && $two eq "--") {
                my $j = index($_, "\n", $i);
                $j = $n if $j < 0;
                $out .= " " x ($j - $i);
                $i = $j;
            } elsif ($two eq "/-") {
                $depth++;
                $out .= "  ";
                $i += 2;
            } elsif ($depth > 0 && $two eq "-/") {
                $depth--;
                $out .= "  ";
                $i += 2;
            } elsif ($depth == 0 && $c eq "r" && ($i == 0 || substr($_, $i - 1, 1) !~ /[\w.\x27]/) && substr($_, $i) =~ /^r(#*)"/) {
                my $close = "\"" . $1;
                my $j = index($_, $close, $i + 2 + length $1);
                $j = $n if $j < 0;
                (my $s = substr($_, $i, $j - $i)) =~ s/[^\n]/ /g;
                $out .= $s . (" " x length $close);
                $i = $j + length $close;
            } elsif ($depth == 0 && $c eq "\x27" && ($i == 0 || substr($_, $i - 1, 1) !~ /[\w.\x27]/) && substr($_, $i) =~ /^(\x27(?:\\.|[^\\\x27\n])\x27)/) {
                $out .= " " x length $1;
                $i += length $1;
            } elsif ($depth == 0 && $c eq "\"") {
                my $j = $i + 1;
                $j += substr($_, $j, 1) eq "\\" ? 2 : 1 while $j < $n && substr($_, $j, 1) ne "\"";
                (my $s = substr($_, $i + 1, $j - $i - 1)) =~ s/[^\n]/ /g;
                $out .= "\"$s\"";
                $i = $j + 1;
            } else {
                $out .= ($depth > 0 && $c ne "\n") ? " " : $c;
                $i++;
            }
        }
        print $out;' "$1"
}

while read -r f; do
    module=$(sed -e 's|/|.|g' -e 's|\.lean$||' <<<"$f")
    if ! code_of Molint.lean | grep -qx "import $module"; then
        echo "Molint.lean doesn't import $module, so lake build never checks $f" >&2
        status=1
    fi
done < <(find Molint -name '*.lean' | sort)

# A declared axiom that no theorem uses yet escapes the axiom check below.
# implemented_by, extern, and unsafe give a definition compiled code that
# no proof is about, and molintmodel, which the differential tests run, is
# that code. skipKernelTC skips the kernel. sorry, admit, and native_decide
# also show in the axioms below, but this names the line.
banned='\b(axiom|sorry|admit|native_decide|unsafe|implemented_by|extern)\b|debug\.skipKernelTC'
while read -r f; do
    if hits=$(code_of "$f" | grep -nE "$banned"); then
        while IFS= read -r hit; do echo "$f:$hit" >&2; done <<<"$hits"
        status=1
    fi
done < <(find Molint -name '*.lean' | sort; echo Molint.lean; echo Main.lean; echo Axioms.lean)
if [ "$status" -ne 0 ]; then
    echo "verify.sh: the proofs above are not checked as written" >&2
    exit 1
fi

lake build
if ! diff <(./theorems.sh) <(grep '^#print axioms' Axioms.lean | sort) >&2; then
    echo "Axioms.lean doesn't list every theorem: rerun ./theorems.sh into it" >&2
    exit 1
fi
printed=$(lake env lean Axioms.lean)
echo "$printed"

theorems=$(grep -c '^#print axioms' Axioms.lean)
if [ "$(grep -c -E "depends on axioms|does not depend on any axioms" <<<"$printed")" -ne "$theorems" ]; then
    echo "not every theorem printed its axioms" >&2
    exit 1
fi
extra=$(grep -o 'axioms: \[[^]]*\]' <<<"$printed" | tr -d '[]' | sed 's/axioms: //' | tr ',' '\n' | tr -d ' ' | grep -v -x -e propext -e Classical.choice -e Quot.sound -e '' || true)
if [ -n "$extra" ]; then
    echo "a theorem rests on more than the standard axioms: $extra" >&2
    exit 1
fi
