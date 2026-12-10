#!/usr/bin/env bash
# Runs every check CI runs. Use it before committing.

set -o pipefail

RED='\033[0;31m'
GREEN='\033[0;32m'
NC='\033[0m'

declare -a failed_tests=()

run_test() {
    local name="$1"
    shift

    echo "=== $name ==="
    if "$@"; then
        echo -e "${GREEN}[$name] OK${NC}"
    else
        echo -e "${RED}[$name] FAILED${NC}"
        failed_tests+=("$name")
    fi
}

run_test "test" go test ./...
run_test "lint" golangci-lint run ./...
# shrink goes first: a declaration it would unexport becomes private to its
# file, and the analyzer then judges that narrower scope.
run_test "shrink" declscope shrink ./...
run_test "declscope" declscope ./...
run_test "spec" ./spec/verify.sh
# The engine is held near full coverage. What is left are guards that no
# input reaches, listed in design/implementation.md.
run_test "coverage" ./coverage.sh
# The proofs, and the differential test that holds the Go rule to their Lean
# port. They need elan: https://github.com/leanprover/elan
run_test "proof" ./proof/verify.sh
run_test "lean-diff" env MOLINT_LEAN_MODEL="$PWD/proof/.lake/build/bin/molintmodel" go test -tags leanmodel -count=1 ./...
# Each seeded bug must make a check fail. It edits files in place.
run_test "controls" ./scripts/controls.sh

echo ""
echo "===== Summary ====="
if [ ${#failed_tests[@]} -eq 0 ]; then
    echo -e "${GREEN}All checks passed!${NC}"
    exit 0
fi
echo -e "${RED}Failed:${NC}"
for t in "${failed_tests[@]}"; do
    echo -e "  ${RED}- $t${NC}"
done
exit 1
