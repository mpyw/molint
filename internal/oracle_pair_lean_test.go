//go:build leanmodel

// The oracle of the pairing rules. It runs the generated functions of
// TestPairingAgreesWithLean and of TestMemoryPairingAgreesWithLean on every
// sequence of choices that fits a budget of calls, and holds what each return
// hands back, the pointer and the result beside it, to the pairs that the
// Lean run semantics (proof/Molint/Pairing/Runs.lean and
// proof/Molint/Memory/Runs.lean) says a run can hand back there.
//
//declscope:namespace leanOracle
package internal

import (
	"encoding/json"
	"fmt"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
)

// leanOraclePairHeader is a generated package of the pairing rules on the
// runtime: the calls that the generators use, each a choice. An error or a
// bool from outside is the bad value when it is nil or true.
const leanOraclePairHeader = `package %s

import "oracle/rt"

type T struct{}

type E struct{}

func (*E) Error() string { return "e" }

func cond() bool { return rt.Cond() }

func f() *T {
	if rt.Out(rt.Ptr) {
		return nil
	}
	return &T{}
}

func g() error {
	if rt.Out(rt.Sec) {
		return nil
	}
	return &E{}
}

func h() bool { return rt.Out(rt.Sec) }

func pIn() *T {
	if rt.In(rt.Ptr) {
		return nil
	}
	return &T{}
}

func eIn() error {
	if rt.In(rt.Sec) {
		return nil
	}
	return &E{}
}

func kIn() bool { return rt.In(rt.Sec) }

func recPE(line int, u *T, e error) (*T, error) {
	rt.Observe(line, u == nil, e == nil)
	return u, e
}

func recPB(line int, u *T, b bool) (*T, bool) {
	rt.Observe(line, u == nil, b)
	return u, b
}

func keep(...any) {}

`

// leanOraclePairFlavor is the dialect of the pairing rules: a pointer and an
// error or a bool.
var leanOraclePairFlavor = &leanOracleFlavor{
	header: leanOraclePairHeader,
	rec:    map[string]string{"*T,error": "recPE", "*T,bool": "recPB"},
	arg:    map[string]string{"*T": "pIn()", "error": "eIn()", "bool": "kIn()"},
	unused: map[string]string{"*T": "nil", "error": "nil", "bool": "false"},
}

// leanOraclePairAnswer is what the model says of the runs of a return.
type leanOraclePairAnswer struct {
	Cut   bool       `json:"cut"`
	Pairs [][]string `json:"pairs"`
}

// leanOraclePairReal is the set of what the pairs of the model can be, as what
// a return hands back: [the pointer is nil, the second result is bad]. A
// value from outside may be bad or not. A clean run takes no bad value from
// outside, so there it is not bad, and a nil that passed a check against nil
// is no run.
func leanOraclePairReal(pairs [][]string) (anySet, clean leanOracleSet) {
	anySet, clean = make(leanOracleSet), make(leanOracleSet)
	ptrAny := map[string][]bool{"nilC": {true}, "nilChecked": {true}, "nonNil": {false}, "unknown": {false, true}}
	ptrClean := map[string][]bool{"nilC": {true}, "nilChecked": nil, "nonNil": {false}, "unknown": {false}}
	secAny := map[string][]bool{"bad": {true}, "good": {false}, "unknown": {false, true}}
	secClean := map[string][]bool{"bad": {true}, "good": {false}, "unknown": {false}}
	for _, p := range pairs {
		if len(p) != 2 {
			panic(fmt.Sprintf("a pair of %d values", len(p)))
		}
		for _, a := range ptrAny[p[0]] {
			for _, b := range secAny[p[1]] {
				anySet[[2]bool{a, b}] = true
			}
		}
		for _, a := range ptrClean[p[0]] {
			for _, b := range secClean[p[1]] {
				clean[[2]bool{a, b}] = true
			}
		}
	}

	return anySet, clean
}

// leanOraclePairModel reads the answers about the returns of a function, one
// each.
func leanOraclePairModel(raws []json.RawMessage, n int) ([]*leanOracleObserved, bool, error) {
	if len(raws) != n {
		return nil, false, fmt.Errorf("%d answers for %d returns", len(raws), n)
	}
	sets := make([]*leanOracleObserved, n)
	cut := false
	for i, raw := range raws {
		var a leanOraclePairAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			return nil, false, err
		}
		anySet, clean := leanOraclePairReal(a.Pairs)
		sets[i] = &leanOracleObserved{any: anySet, clean: clean}
		cut = cut || a.Cut
	}

	return sets, cut, nil
}

// leanOraclePairRequest asks the Lean model what each return of a function can
// hand back.
func leanOraclePairRequest(fn string) func(string, []*leanOracleRet, []int, int) []map[string]any {
	return func(_ string, rets []*leanOracleRet, cost []int, budget int) []map[string]any {
		requests := make([]map[string]any, len(rets))
		for i, r := range rets {
			requests[i] = map[string]any{"fn": fn, "prog": r.prog, "cost": cost, "budget": budget, "fuel": leanOracleFuel}
		}

		return requests
	}
}

// leanOraclePairs writes a set of what a return hands back: the pointer and
// the second result, each "nil" or "val" for the pointer and "bad" or "ok"
// for the second.
func leanOraclePairs(pairs ...string) leanOracleSet {
	set := make(leanOracleSet)
	for _, p := range pairs {
		var ptr, sec string
		if _, err := fmt.Sscanf(p, "%3s/%s", &ptr, &sec); err != nil {
			panic(err)
		}
		set[[2]bool{ptr == "nil", sec == "bad"}] = true
	}

	return set
}

func TestPairingMatchesRuns(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanWriteSources(t, dir)
	sink := &leanSink{packages: make(map[string]*leanPackage)}
	infos := make(map[string]*leanOracleFnInfo)
	analysistest.Run(t, dir, leanOracleProbe("leanoraclepair", leanProbe(sink), leanGenerated, nil, infos, new(sync.Mutex)), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, _ := leanCollect(t, sink, sources, paths)
	// No report is excused for failing Prog.wf (wfFn is empty): the rule takes
	// the later of two φ-nodes' blocks (issue #65), so a report on a program
	// whose two results are φ-nodes of different blocks has a run too, and no
	// generated program has a dead check that the analyzer reports.
	fam := &leanOracleFamily{
		fl: leanOraclePairFlavor, zero: [2]bool{true, true}, sources: sources, infos: infos,
		rets: make(map[string][]*leanOracleRet), starts: make(map[string]map[string]int),
		request: leanOraclePairRequest("pairingruns"), model: leanOraclePairModel,
		fixedPkg: "fixed", fixed: leanOraclePairFixed(), floors: leanOraclePairFloors,
		minFunctions: 3000, minSeveral: 1287, minDeepened: 39, maxUndecided: 0,
	}
	for _, c := range cases {
		fam.rets[c.pkg+"."+c.fn] = append(fam.rets[c.pkg+"."+c.fn],
			&leanOracleRet{pkg: c.pkg, fn: c.fn, line: c.line, analyzer: sink.packages[c.pkg].reported[c.pos], prog: c.prog})
	}
	for _, path := range paths {
		fam.starts[path] = leanOracleStarts(t, dir, path)
	}
	fam.run(t, start)
}

// leanOraclePairFixed is what the returns of the fixed program hand back,
// worked out by hand.
func leanOraclePairFixed() map[string][]leanOracleWant {
	return map[string][]leanOracleWant{
		// u, err start as a built value with the bad result, and the loop
		// stores a nil with a good one. After a round the pair is (nil, ok),
		// and `if b` makes the pointer a built value. The nil with the bad
		// result is never returned. A true b is a bad value from outside.
		"Mismatched": {{
			leanOraclePairs("val/bad", "nil/ok", "val/ok"),
			leanOraclePairs("val/bad", "nil/ok"),
		}},
	}
}

// leanOraclePairFloors is how many returns of each shape the test must have
// compared, a quarter of what the generators gave when it was written.
var leanOraclePairFloors = map[string]int{
	"no other branch, no run hands back the zero value":                                      1690,
	"no other branch, the zero value from constants on a run with no bad value from outside": 1516,
	"no other branch, the zero value only when a bad value came from outside":                1511,
	"no other branch, both the zero value and another":                                       2138,
	"no other branch, no run reaches the return within the budget":                           36,
	"other branches, the runs hand back what the model lists":                                586,
	"other branches, the model lists more than the runs hand back":                           42,
	"other branches, the zero value from constants on a run with no bad value from outside":  64,
	"the exploration of the function ran past the budget":                                    2722,
	"a value the model does not follow, so only the runs in the model are held":              0,
}
