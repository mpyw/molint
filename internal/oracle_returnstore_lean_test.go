//go:build leanmodel

// The oracle of the return store. It runs every function of the shape
// `defer ...; return V` that TestReturnStoreAgreesWithLean generates, on every
// choice of the calls it makes, and holds what the caller gets to the values
// that the Lean run semantics (proof/Molint/ReturnStore/Runs.lean) says a run
// can load. Then it holds the analyzer to the real runs: with no deferred
// literal that writes the result, the analyzer reports the return exactly when
// some run returns the nil constant, and with one it does not, in both
// directions (the accepted gap of design/rules.md).
//
// The value is the one the caller gets, after the deferred calls ran. A
// deferred literal may write the result, so the recorder is the first defer of
// the function, which runs last.
//
//declscope:namespace leanReturnStore
package internal

import (
	"encoding/json"
	"fmt"
	"go/token"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/molint/internal/leanmodel"
)

// leanReturnStoreOracleHeader is the generated package of the return store on the
// runtime: a call whose result the analyzer cannot see is a choice, and nil is
// the bad value.
const leanReturnStoreOracleHeader = `package %s

import "oracle/rt"

type T struct{}

func f() *T {
	if rt.Out(rt.Ptr) {
		return nil
	}
	return &T{}
}

func sink(*T) {}

`

var leanReturnStoreOracleFlavor = &leanOracleFlavor{header: leanReturnStoreOracleHeader, verbatim: true}

// leanReturnStoreOracleLine is the line the recorder gives the one return of a
// function.
const leanReturnStoreOracleLine = 1

// leanReturnStoreOracleRecorded puts the recorder at the top of a generated function:
// what the caller gets is what `p` holds when the last deferred call is done.
func leanReturnStoreOracleRecorded(src string) string {
	const open = "(p *T) {\n"
	return strings.Replace(src, open, open+fmt.Sprintf("\tdefer func() { rt.Observe(%d, p == nil, false) }()\n", leanReturnStoreOracleLine), 1)
}

// leanReturnStoreOracleAnswer is what the model says of the runs of a function.
type leanReturnStoreOracleAnswer struct {
	Values []string `json:"values"`
}

// leanReturnStoreOracleReal is the set of what the values of the model are, as what a
// return hands back: [the result is nil, false]. A nil that came from outside
// is a value of the run only when it took a bad value from outside.
func leanReturnStoreOracleReal(values []string) (anySet, clean leanOracleSet) {
	anySet, clean = make(leanOracleSet), make(leanOracleSet)
	for _, v := range values {
		switch v {
		case "nilC":
			anySet[[2]bool{true, false}], clean[[2]bool{true, false}] = true, true
		case "nilOut":
			anySet[[2]bool{true, false}] = true
		case "nonNil":
			anySet[[2]bool{false, false}], clean[[2]bool{false, false}] = true, true
		default:
			panic("unknown value " + v)
		}
	}

	return anySet, clean
}

// leanReturnStoreOracleCase is one function, as it was held to its runs.
type leanReturnStoreOracleCase struct {
	name     string
	prog     *leanReturnStoreProg
	analyzer bool
	real     *leanOracleObserved
}

// writes reports whether a deferred literal writes the result.
func (c *leanReturnStoreOracleCase) writes() bool {
	return slices.ContainsFunc(c.prog.Deferred, func(e string) bool { return e != "keeps" })
}

// nilConst reports whether some run returned the nil constant: a nil on a run
// that took no bad value from outside.
func (c *leanReturnStoreOracleCase) nilConst() bool { return c.real.clean[[2]bool{true, false}] }

func TestReturnStoreMatchesRuns(t *testing.T) {
	dir := t.TempDir()
	sources, pkg := leanReturnStoreSources(t, dir)
	var returns []leanReturnStoreReturn
	reported := make(map[token.Pos]bool)
	analysistest.Run(t, dir, leanReturnStoreProbe(&returns, reported), pkg)
	if t.Failed() {
		t.FailNow()
	}
	if len(returns) != len(sources) {
		t.Fatalf("the probe read %d of %d functions", len(returns), len(sources))
	}
	funcs := make(map[string]string)
	for name, src := range sources {
		funcs[name] = leanReturnStoreOracleRecorded(src)
	}
	reports := leanOracleExplore(t, leanReturnStoreOracleFlavor, []leanOraclePackage{{name: pkg, funcs: funcs}}, leanOracleBudget)

	var cases []*leanReturnStoreOracleCase
	var requests []map[string]any
	for _, r := range returns {
		if r.prog == nil {
			t.Errorf("%s: outside the model: %s\n%s", r.name, r.skip, sources[r.name])

			continue
		}
		rep, ok := reports[pkg+"."+r.name]
		if !ok {
			t.Fatalf("%s: the generated program reported nothing", r.name)
		}
		if rep.Cut > 0 || rep.Runs == 0 {
			t.Errorf("%s: %d runs finished and %d ran past the budget, want runs and none cut", r.name, rep.Runs, rep.Cut)
		}
		cases = append(cases, &leanReturnStoreOracleCase{
			name: r.name, prog: r.prog, analyzer: reported[r.pos], real: leanOracleObserve(rep, leanReturnStoreOracleLine),
		})
		requests = append(requests, map[string]any{"fn": "returnstoreruns", "stored": r.prog.Stored, "deferred": r.prog.Deferred})
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanReturnStoreOracleAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c := cases[i]
		anySet, clean := leanReturnStoreOracleReal(a.Values)
		// The function branches on nothing, so the model and the runs have the
		// same values, and the same on the runs that took no bad value from
		// outside.
		if !leanReturnStoreOracleEqualSets(c.real.any, anySet) || !leanReturnStoreOracleEqualSets(c.real.clean, clean) {
			t.Errorf("%s: the runs hand back %s (with no bad value from outside, %s), and the model lists %s (%s)\n%s",
				c.name, leanOracleShow(c.real.any), leanOracleShow(c.real.clean), leanOracleShow(anySet), leanOracleShow(clean), sources[c.name])
		}
		// With no literal that writes the result, a report is exact: the
		// analyzer reports the return when some run returns the nil constant,
		// and only then. With one, the verdict is the stored value's and the
		// run is the literal's, so the two need not agree.
		if !c.writes() && c.analyzer != c.nilConst() {
			t.Errorf("%s: no deferred literal writes the result, the analyzer reports it: %v, and a run returns the nil constant: %v\n%s",
				c.name, c.analyzer, c.nilConst(), sources[c.name])
		}
	}
	leanReturnStoreOracleFloors(t, cases)
}

func leanReturnStoreOracleEqualSets(a, b leanOracleSet) bool {
	return leanOracleSubset(a, b) && leanOracleSubset(b, a)
}

// leanReturnStoreOracleFloors fails the test when a shape that must be compared was
// not.
func leanReturnStoreOracleFloors(t *testing.T, cases []*leanReturnStoreOracleCase) {
	t.Helper()
	// Every function of the shape: 3 stored operands, and 1 + 4 + 16 lists.
	if want := 3 * (1 + 4 + 16); len(cases) != want {
		t.Errorf("compared %d functions, want %d", len(cases), want)
	}
	floors := []struct {
		name  string
		floor int
		ok    func(c *leanReturnStoreOracleCase) bool
	}{
		{"no deferred literal writes: reported, and a run returns the nil constant", 1, func(c *leanReturnStoreOracleCase) bool {
			return !c.writes() && c.analyzer && c.nilConst()
		}},
		{"no deferred literal writes: silent, and no run returns the nil constant", 1, func(c *leanReturnStoreOracleCase) bool {
			return !c.writes() && !c.analyzer && !c.nilConst()
		}},
		{"no deferred literal writes: silent, and a run returns a nil from outside", 1, func(c *leanReturnStoreOracleCase) bool {
			return !c.writes() && !c.analyzer && c.real.any[[2]bool{true, false}] && !c.nilConst()
		}},
		{"a deferred literal writes: reported, and no run returns the nil constant", 3, func(c *leanReturnStoreOracleCase) bool {
			return c.writes() && c.analyzer && !c.nilConst()
		}},
		{"a deferred literal writes: silent, and a run returns the nil constant", 3, func(c *leanReturnStoreOracleCase) bool {
			return c.writes() && !c.analyzer && c.nilConst()
		}},
		{"a run returns a nil and a value that is not nil", 5, func(c *leanReturnStoreOracleCase) bool {
			return c.real.any[[2]bool{true, false}] && c.real.any[[2]bool{false, false}]
		}},
		{"two deferred literals", 12, func(c *leanReturnStoreOracleCase) bool { return len(c.prog.Deferred) == 2 }},
	}
	for _, e := range []string{"keeps", "setsNil", "setsLit", "setsOut"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *leanReturnStoreOracleCase) bool
		}{"a deferred literal " + e, 6, func(c *leanReturnStoreOracleCase) bool { return slices.Contains(c.prog.Deferred, e) }})
	}
	for _, s := range []string{"nil", "lit", "out"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *leanReturnStoreOracleCase) bool
		}{"stores " + s, 5, func(c *leanReturnStoreOracleCase) bool { return c.prog.Stored == s }})
	}
	for _, f := range floors {
		n := 0
		for _, c := range cases {
			if f.ok(c) {
				n++
			}
		}
		t.Logf("shape %-80s %d (floor %d)", f.name, n, f.floor)
		if n < f.floor {
			t.Errorf("shape %q: %d functions, want at least %d", f.name, n, f.floor)
		}
	}
}
