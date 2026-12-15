//go:build leanmodel

// The oracle of the pairing rules. It runs the generated functions of
// TestPairingAgreesWithLean and of TestMemoryPairingAgreesWithLean on every
// sequence of choices that fits a budget of calls, and holds what each return
// hands back, the pointer and the result beside it, to the pairs that the
// Lean run semantics (proof/Molint/Pairing/Runs.lean and
// proof/Molint/Memory/Runs.lean) says a run can hand back there.
//
//declscope:namespace leanPairing
package internal

import (
	"encoding/json"
	"fmt"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
)

// leanPairingOracleHeader is a generated package of the pairing rules on the
// runtime: the calls that the generators use, each a choice. An error or a
// bool from outside is the bad value when it is nil or true.
const leanPairingOracleHeader = `package %s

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

// leanPairingOracleFlavor is the dialect of the pairing rules: a pointer and an
// error or a bool.
//
//declscope:shared // TestMemoryPairingMatchesRuns asks the same
var leanPairingOracleFlavor = &leanOracleFlavor{
	header: leanPairingOracleHeader,
	rec:    map[string]string{"*T,error": "recPE", "*T,bool": "recPB"},
	arg:    map[string]string{"*T": "pIn()", "error": "eIn()", "bool": "kIn()"},
	unused: map[string]string{"*T": "nil", "error": "nil", "bool": "false"},
}

// leanPairingOracleAnswer is what the model says of the runs of a return.
type leanPairingOracleAnswer struct {
	Cut   bool       `json:"cut"`
	Pairs [][]string `json:"pairs"`
}

// leanPairingOracleReal is the set of what the pairs of the model can be, as what
// a return hands back: [the pointer is nil, the second result is bad]. A
// value from outside may be bad or not. A clean run takes no bad value from
// outside, so there it is not bad, and a nil that passed a check against nil
// is no run.
func leanPairingOracleReal(pairs [][]string) (anySet, clean leanOracleSet) {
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

// leanPairingOracleModel reads the answers about the returns of a function, one
// each.
//
//declscope:shared // TestMemoryPairingMatchesRuns asks the same
func leanPairingOracleModel(raws []json.RawMessage, n int) ([]*leanOracleObserved, bool, error) {
	if len(raws) != n {
		return nil, false, fmt.Errorf("%d answers for %d returns", len(raws), n)
	}
	sets := make([]*leanOracleObserved, n)
	cut := false
	for i, raw := range raws {
		var a leanPairingOracleAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			return nil, false, err
		}
		anySet, clean := leanPairingOracleReal(a.Pairs)
		sets[i] = &leanOracleObserved{any: anySet, clean: clean}
		cut = cut || a.Cut
	}

	return sets, cut, nil
}

// leanPairingOracleRequest asks the Lean model what each return of a function can
// hand back.
//
//declscope:shared // TestMemoryPairingMatchesRuns asks the same
func leanPairingOracleRequest(fn string) func(string, []*leanOracleRet, []int, int) []map[string]any {
	return func(_ string, rets []*leanOracleRet, cost []int, budget int) []map[string]any {
		requests := make([]map[string]any, len(rets))
		for i, r := range rets {
			requests[i] = map[string]any{"fn": fn, "prog": r.prog, "cost": cost, "budget": budget, "fuel": leanOracleFuel}
		}

		return requests
	}
}

// leanPairingOracleSet writes a set of what a return hands back: the pointer and
// the second result, each "nil" or "val" for the pointer and "bad" or "ok"
// for the second.
//
//declscope:shared // TestMemoryPairingMatchesRuns asks the same
func leanPairingOracleSet(pairs ...string) leanOracleSet {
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
	sources, paths := leanPairingWriteSources(t, dir)
	sink := &leanPairingSink{packages: make(map[string]*leanPairingPackage)}
	infos := make(map[string]*leanOracleFnInfo)
	analysistest.Run(t, dir, leanOracleProbe("leanoraclepair", leanPairingProbe(sink), leanGenerated, nil, infos, new(sync.Mutex)), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, _ := leanPairingCollect(t, sink, sources, paths)
	fam := &leanOracleFamily{
		fl: leanPairingOracleFlavor, zero: [2]bool{true, true}, sources: sources, infos: infos,
		rets: make(map[string][]*leanOracleRet), starts: make(map[string]map[string]int),
		request: leanPairingOracleRequest("pairingruns"), model: leanPairingOracleModel,
		fixedPkg: "fixed", fixed: leanPairingOracleFixed(), floors: leanPairingOracleFloors,
		minFunctions: 3000, minSeveral: 1287, minDeepened: 39, maxUndecided: 0, wfFn: "pairing",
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

// leanPairingOracleFixed is what the returns of the fixed program hand back,
// worked out by hand.
func leanPairingOracleFixed() map[string][]leanOracleWant {
	return map[string][]leanOracleWant{
		// u, err start as a built value with the bad result, and the loop
		// stores a nil with a good one. After a round the pair is (nil, ok),
		// and `if b` makes the pointer a built value. The nil with the bad
		// result is never returned. A true b is a bad value from outside.
		"Mismatched": {{
			leanPairingOracleSet("val/bad", "nil/ok", "val/ok"),
			leanPairingOracleSet("val/bad", "nil/ok"),
		}},
	}
}

// leanPairingOracleFloors is how many returns of each shape the test must have
// compared, a quarter of what the generators gave when it was written.
var leanPairingOracleFloors = map[string]int{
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
