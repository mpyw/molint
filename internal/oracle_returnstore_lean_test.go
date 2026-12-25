//go:build leanmodel

// The oracle of the return store. It runs every function of the shape
// `defer ...; return V` that TestReturnStoreJudgesTheStoredValue generates, on
// every choice of the calls it makes, and holds what the caller gets to the
// last value written. Then it holds the analyzer to the real runs: with no
// deferred literal that writes the result, the analyzer reports the return
// exactly when some run returns the nil constant, and with one it does not, in
// both directions (the accepted gap of design/rules.md).
//
// The value is the one the caller gets, after the deferred calls ran. A
// deferred literal may write the result, so the recorder is the first defer of
// the function, which runs last.
//
//declscope:namespace returnStore
package internal

import (
	"fmt"
	"go/token"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis/analysistest"
)

// returnStoreOracleHeader is the generated package of the return store on the
// runtime: a call whose result the analyzer cannot see is a choice, and nil is
// the bad value.
const returnStoreOracleHeader = `package %s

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

var returnStoreOracleFlavor = &leanOracleFlavor{header: returnStoreOracleHeader, verbatim: true}

// returnStoreOracleLine is the line the recorder gives the one return of a
// function.
const returnStoreOracleLine = 1

// returnStoreOracleRecorded puts the recorder at the top of a generated function:
// what the caller gets is what `p` holds when the last deferred call is done.
func returnStoreOracleRecorded(src string) string {
	const open = "(p *T) {\n"
	return strings.Replace(src, open, open+fmt.Sprintf("\tdefer func() { rt.Observe(%d, p == nil, false) }()\n", returnStoreOracleLine), 1)
}

// returnStoreOracleValues is what the caller gets, over the runs of a program, as
// what a return hands back: [the result is nil, false]. clean leaves out the
// runs that took a bad value from outside.
func returnStoreOracleValues(p *returnStoreProg) (anySet, clean leanOracleSet) {
	isNil, notNil := [2]bool{true, false}, [2]bool{false, false}
	switch p.last() {
	case "nil":
		anySet, clean = leanOracleSet{isNil: true}, leanOracleSet{isNil: true}
	case "lit":
		anySet, clean = leanOracleSet{notNil: true}, leanOracleSet{notNil: true}
	default:
		anySet, clean = leanOracleSet{isNil: true, notNil: true}, leanOracleSet{notNil: true}
	}
	// A call that a later literal overwrites still makes the run unclean, but
	// each program has a run where every call gives a good value.
	return anySet, clean
}

// returnStoreOracleCase is one function, as it was held to its runs.
type returnStoreOracleCase struct {
	name     string
	prog     *returnStoreProg
	analyzer bool
	real     *leanOracleObserved
}

// writes reports whether a deferred literal writes the result.
func (c *returnStoreOracleCase) writes() bool {
	return slices.ContainsFunc(c.prog.deferred, func(e string) bool { return e != "keeps" })
}

// nilConst reports whether some run returned the nil constant: a nil on a run
// that took no bad value from outside.
func (c *returnStoreOracleCase) nilConst() bool { return c.real.clean[[2]bool{true, false}] }

func TestReturnStoreMatchesRuns(t *testing.T) {
	dir := t.TempDir()
	sources, pkg := returnStoreSources(t, dir)
	var returns []returnStoreReturn
	reported := make(map[token.Pos]bool)
	analysistest.Run(t, dir, returnStoreProbe(&returns, reported), pkg)
	if t.Failed() {
		t.FailNow()
	}
	if len(returns) != len(sources) {
		t.Fatalf("the probe read %d of %d functions", len(returns), len(sources))
	}
	funcs := make(map[string]string)
	for name, src := range sources {
		funcs[name] = returnStoreOracleRecorded(src)
	}
	reports := leanOracleExplore(t, returnStoreOracleFlavor, []leanOraclePackage{{name: pkg, funcs: funcs}}, leanOracleBudget)

	var cases []*returnStoreOracleCase
	for _, r := range returns {
		if r.prog == nil {
			t.Errorf("%s: outside the shape: %s\n%s", r.name, r.skip, sources[r.name])

			continue
		}
		rep, ok := reports[pkg+"."+r.name]
		if !ok {
			t.Fatalf("%s: the generated program reported nothing", r.name)
		}
		if rep.Cut > 0 || rep.Runs == 0 {
			t.Errorf("%s: %d runs finished and %d ran past the budget, want runs and none cut", r.name, rep.Runs, rep.Cut)
		}
		cases = append(cases, &returnStoreOracleCase{
			name: r.name, prog: r.prog, analyzer: reported[r.pos], real: leanOracleObserve(rep, returnStoreOracleLine),
		})
	}
	for _, c := range cases {
		anySet, clean := returnStoreOracleValues(c.prog)
		// The function branches on nothing, so the last value written gives the
		// values of the runs, and the same on the runs that took no bad value from
		// outside.
		if !returnStoreOracleEqualSets(c.real.any, anySet) || !returnStoreOracleEqualSets(c.real.clean, clean) {
			t.Errorf("%s: the runs hand back %s (with no bad value from outside, %s), and the last value written gives %s (%s)\n%s",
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
	returnStoreOracleFloors(t, cases)
}

func returnStoreOracleEqualSets(a, b leanOracleSet) bool {
	return leanOracleSubset(a, b) && leanOracleSubset(b, a)
}

// returnStoreOracleFloors fails the test when a shape that must be compared was
// not.
func returnStoreOracleFloors(t *testing.T, cases []*returnStoreOracleCase) {
	t.Helper()
	// Every function of the shape: 3 stored operands, and 1 + 4 + 16 + 64 lists.
	if want := 3 * (1 + 4 + 16 + 64); len(cases) != want {
		t.Errorf("compared %d functions, want %d", len(cases), want)
	}
	floors := []struct {
		name  string
		floor int
		ok    func(c *returnStoreOracleCase) bool
	}{
		{"no deferred literal writes: reported, and a run returns the nil constant", 1, func(c *returnStoreOracleCase) bool {
			return !c.writes() && c.analyzer && c.nilConst()
		}},
		{"no deferred literal writes: silent, and no run returns the nil constant", 1, func(c *returnStoreOracleCase) bool {
			return !c.writes() && !c.analyzer && !c.nilConst()
		}},
		{"no deferred literal writes: silent, and a run returns a nil from outside", 1, func(c *returnStoreOracleCase) bool {
			return !c.writes() && !c.analyzer && c.real.any[[2]bool{true, false}] && !c.nilConst()
		}},
		{"a deferred literal writes: reported, and no run returns the nil constant", 3, func(c *returnStoreOracleCase) bool {
			return c.writes() && c.analyzer && !c.nilConst()
		}},
		{"a deferred literal writes: silent, and a run returns the nil constant", 3, func(c *returnStoreOracleCase) bool {
			return c.writes() && !c.analyzer && c.nilConst()
		}},
		{"a run returns a nil and a value that is not nil", 5, func(c *returnStoreOracleCase) bool {
			return c.real.any[[2]bool{true, false}] && c.real.any[[2]bool{false, false}]
		}},
		{"three deferred literals", 12, func(c *returnStoreOracleCase) bool { return len(c.prog.deferred) == 3 }},
	}
	for _, e := range []string{"keeps", "setsNil", "setsLit", "setsOut"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *returnStoreOracleCase) bool
		}{"a deferred literal " + e, 6, func(c *returnStoreOracleCase) bool { return slices.Contains(c.prog.deferred, e) }})
	}
	for _, s := range []string{"nil", "lit", "out"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *returnStoreOracleCase) bool
		}{"stores " + s, 5, func(c *returnStoreOracleCase) bool { return c.prog.stored == s }})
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
