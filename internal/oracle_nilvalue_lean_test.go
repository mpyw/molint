//go:build leanmodel

// The oracle of the nil value rule. It runs the generated functions of
// TestNilValueAgreesWithLean on every sequence of choices that fits a budget
// of calls, and holds what each return hands back to the values that the Lean
// run semantics (proof/Molint/NilValue/Runs.lean) says a run can hand back
// there. The same test, with a mo.Result in place of a pointer, is the
// oracle of result-zero.
//
//declscope:namespace leanNilValue
package internal

import (
	"encoding/json"
	"fmt"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
)

// leanNilValueOracleHeader is a generated package of the nil value rule on the
// runtime: the calls that the generators use, each a choice.
const leanNilValueOracleHeader = `package %s

import "oracle/rt"

type T struct{}

func cond() bool { return rt.Cond() }

func f() *T {
	if rt.Out(rt.Ptr) {
		return nil
	}
	return &T{}
}

func pIn() *T {
	if rt.In(rt.Ptr) {
		return nil
	}
	return &T{}
}

func kIn() bool { return rt.In(rt.Ctl) }

func recP(line int, u *T) *T {
	rt.Observe(line, u == nil, false)
	return u
}

`

// leanNilValueOracleFlavor is the pointer dialect of the nil value rule.
var leanNilValueOracleFlavor = &leanOracleFlavor{
	header: leanNilValueOracleHeader,
	rec:    map[string]string{"*T": "recP"},
	arg:    map[string]string{"*T": "pIn()", "bool": "kIn()"},
	unused: map[string]string{"*T": "nil", "bool": "false"},
}

// leanNilValueOracleResultHeader is the same in the dialect of result-zero.
const leanNilValueOracleResultHeader = `package %s

import (
	"oracle/rt"

	"github.com/samber/mo"
)

func cond() bool { return rt.Cond() }

func f() mo.Result[int] {
	if rt.Out(rt.Ptr) {
		return mo.Result[int]{}
	}
	return mo.Ok(1)
}

func pIn() mo.Result[int] {
	if rt.In(rt.Ptr) {
		return mo.Result[int]{}
	}
	return mo.Ok(1)
}

func kIn() bool { return rt.In(rt.Ctl) }

func recR(line int, r mo.Result[int]) mo.Result[int] {
	rt.Observe(line, r == (mo.Result[int]{}), false)
	return r
}

`

var leanNilValueOracleResultFlavor = &leanOracleFlavor{
	header: leanNilValueOracleResultHeader,
	rec:    map[string]string{"mo.Result[int]": "recR"},
	arg:    map[string]string{"mo.Result[int]": "pIn()", "bool": "kIn()"},
	unused: map[string]string{"mo.Result[int]": "mo.Result[int]{}", "bool": "false"},
	mo:     true,
}

// leanNilValueOracleUse is a use, as proof/Molint/NilValue/Json.lean reads it.
type leanNilValueOracleUse struct {
	Ret   int     `json:"ret"`
	V     leanRef `json:"v"`
	Check string  `json:"check"`
}

// leanNilValueOracleAnswer is what the model says of the uses of a function.
type leanNilValueOracleAnswer struct {
	Cut    bool       `json:"cut"`
	Values [][]string `json:"values"`
}

// leanNilValueOracleReal is the set of what a value of the model can be, as what
// a return hands back. A value from outside may be the zero value or not. A
// clean run takes no zero value from outside, so there it is not the zero
// value, and the one that passed a check against the zero is no run.
func leanNilValueOracleReal(values []string) (anySet, clean leanOracleSet) {
	anySet, clean = make(leanOracleSet), make(leanOracleSet)
	for _, v := range values {
		switch v {
		case "bad":
			anySet[[2]bool{true, false}], clean[[2]bool{true, false}] = true, true
		case "badChecked":
			anySet[[2]bool{true, false}] = true
		case "good":
			anySet[[2]bool{false, false}], clean[[2]bool{false, false}] = true, true
		case "unknown":
			anySet[[2]bool{true, false}], anySet[[2]bool{false, false}] = true, true
			clean[[2]bool{false, false}] = true
		default:
			panic("unknown value " + v)
		}
	}

	return anySet, clean
}

func TestNilValueMatchesRuns(t *testing.T) {
	leanNilValueOracleAgrees(t, leanNilValueNil, leanNilValueOracleFlavor)
}

func TestResultZeroMatchesRuns(t *testing.T) {
	leanNilValueOracleAgrees(t, leanNilValueResult, leanNilValueOracleResultFlavor)
}

func leanNilValueOracleAgrees(t *testing.T, d *leanNilValueDialect, fl *leanOracleFlavor) {
	start := time.Now()
	dir := t.TempDir()
	d.setup(t, dir)
	sources, paths := d.writeSources(t, dir)
	sink := &leanNilValueSink{packages: make(map[string]*leanNilValuePackage)}
	infos := make(map[string]*leanOracleFnInfo)
	analysistest.Run(t, dir, leanOracleProbe("leanoracle"+d.prefix, d.probe(sink), d.generated, nil, infos, new(sync.Mutex)), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, _ := leanNilValueCollect(t, sink, sources, paths)
	fam := &leanOracleFamily{
		fl: fl, zero: [2]bool{true, false}, sources: sources, infos: infos,
		rets: make(map[string][]*leanOracleRet), starts: make(map[string]map[string]int),
		request: leanNilValueOracleRequest, model: leanNilValueOracleModel,
		fixedPkg: d.fixed, fixed: leanNilValueOracleFixed(), floors: leanNilValueOracleFloors,
		minFunctions: 3000, minSeveral: 1859, minDeepened: 7,
	}
	for _, c := range cases {
		// The header's own functions have the shape of a generated one.
		if _, ok := sources[c.pkg+"."+c.fn]; ok {
			fam.rets[c.pkg+"."+c.fn] = append(fam.rets[c.pkg+"."+c.fn],
				&leanOracleRet{pkg: c.pkg, fn: c.fn, line: c.line, analyzer: sink.packages[c.pkg].reported[c.pos], prog: c.prog})
		}
	}
	for _, path := range paths {
		fam.starts[path] = leanOracleStarts(t, dir, path)
	}
	fam.run(t, start)
}

// leanNilValueOracleRequest asks the Lean model what the returns of a function can
// hand back.
func leanNilValueOracleRequest(_ string, rets []*leanOracleRet, cost []int, budget int) []map[string]any {
	prog := rets[0].prog.(*leanNilValueProg)
	uses := make([]leanNilValueOracleUse, len(rets))
	for i, r := range rets {
		p := r.prog.(*leanNilValueProg)
		uses[i] = leanNilValueOracleUse{Ret: p.Ret, V: p.RetV, Check: p.RetCheck}
	}

	return []map[string]any{{
		"fn": "nilvalueruns", "preds": prog.Preds, "phis": prog.Phis, "uses": uses,
		"cost": cost, "budget": budget, "fuel": leanOracleFuel,
	}}
}

func leanNilValueOracleModel(raws []json.RawMessage, n int) ([]*leanOracleObserved, bool, error) {
	var a leanNilValueOracleAnswer
	if err := json.Unmarshal(raws[0], &a); err != nil {
		return nil, false, err
	}
	if len(a.Values) != n {
		return nil, false, fmt.Errorf("%d values for %d returns", len(a.Values), n)
	}
	sets := make([]*leanOracleObserved, n)
	for i, values := range a.Values {
		anySet, clean := leanNilValueOracleReal(values)
		sets[i] = &leanOracleObserved{any: anySet, clean: clean}
	}

	return sets, a.Cut, nil
}

// leanNilValueOracleFixed is what the returns of the fixed programs hand back,
// worked out by hand from each program. The returns are in the order they are
// written.
func leanNilValueOracleFixed() map[string][]leanOracleWant {
	both, val := leanOracleVals("nil", "val"), leanOracleVals("val")
	same := func(s leanOracleSet) leanOracleWant { return leanOracleWant{s, s} }

	return map[string][]leanOracleWant{
		// a, b = b, nil: the nil reaches a in the second round.
		"Swap": {same(both)},
		// a, b = b, a swaps two built values.
		"Cycle": {same(val)},
		// k decides both the nil store in the loop and the return. With k,
		// the nil swaps into b in the second round, and `return b` has it
		// without a zero from outside. Without k the loop stores no nil, so
		// `return a` has one only if f() brought it.
		"Memo": {same(both), {both, val}},
		// k decides which of a and b reads the other.
		"Memo2": {same(both), same(both)},
		// y is nil from the second round, if the first left k false; the
		// third return is a built value.
		"Memo3": {same(both), same(both), same(val)},
		// the nil that f() may bring is replaced.
		"CheckStops": {same(val)},
		// b is checked before a reads it.
		"LoopCheck": {same(val)},
		// the first return is never reached, p is an argument.
		"Dead": {{leanOracleVals(), leanOracleVals()}, {both, val}},
	}
}

// leanNilValueOracleFloors is how many returns of each shape the test must have
// compared, a quarter of what the generators gave when it was written.
var leanNilValueOracleFloors = map[string]int{
	"no other branch, no run hands back the zero value":                                      274,
	"no other branch, the zero value from constants on a run with no bad value from outside": 360,
	"no other branch, the zero value only when a bad value came from outside":                358,
	"no other branch, both the zero value and another":                                       453,
	"no other branch, no run reaches the return within the budget":                           2,
	"other branches, the runs hand back what the model lists":                                4104,
	"other branches, the model lists more than the runs hand back":                           1964,
	"other branches, the zero value from constants on a run with no bad value from outside":  1107,
	"the exploration of the function ran past the budget":                                    2602,
	"a value the model does not follow, so only the runs in the model are held":              0,
}
