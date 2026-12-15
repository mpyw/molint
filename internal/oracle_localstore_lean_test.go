//go:build leanmodel

// The oracle of the loads of a variable that SSA does not lift. It runs the
// generated functions of TestLocalStoreAgreesWithLean on every sequence of
// choices that fits a budget of calls, and holds the value that each judged
// load reads to the values that the Lean run semantics
// (proof/Molint/LocalStore/Runs.lean) says a run can read there.
//
// What the real program does is what the model says of the code that holds
// the address of p:
//
//   - A function with a named result is recorded after its deferred calls ran
//     (`late`), because the caller gets p then, and the model puts the hold of
//     a deferred literal before the load. A `return p` is recorded where it
//     stands.
//   - `keep(&p)` stores a value from outside, a call of f(), which is what the
//     model reads a call that takes the address as (`setsOut`). It makes one
//     choice, which the cost of its block counts, as the calls of a literal do.
//
// The model is coarser than the program on purpose in two places, and the
// test says which it checks there.
//
//   - A branch on a value (a check, `if p == nil`) is taken either way by the
//     model, so such a function (`checked`) is only held to "what a run hands
//     back is in the model's list".
//   - A literal that stores into p on a condition (`if p == nil { p = v }`) is
//     read by the extractor as an unconditional store, which the program does
//     not do. For such a function (`loose`) the model's read of the literal is
//     a store of a value from outside, which any value fits, and only the
//     values of runs that took no bad value from outside are not compared.
//
// A variable the rule does not follow (the address is passed on, or a literal
// stores into it) is silent by design. Its runs are held to the model as the
// others are, and nothing is claimed of what the analyzer reports there.
//
//declscope:namespace leanLocalStore
package internal

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/ssa"
)

// leanLocalStoreOracleHeader is a generated package of the local store rule on the
// runtime. A value from outside is nil when a choice says so.
const leanLocalStoreOracleHeader = `package %s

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

func sink(*T) {}

func keep(pp **T) { *pp = f() }

func cleanup() {}

func recP(line int, u *T) *T {
	rt.Observe(line, u == nil, false)
	return u
}

`

var leanLocalStoreOracleFlavor = &leanOracleFlavor{
	header: leanLocalStoreOracleHeader,
	rec:    map[string]string{"*T": "recP"},
	arg:    map[string]string{"*T": "pIn()", "bool": "kIn()"},
	unused: map[string]string{"*T": "nil", "bool": "false"},
	late:   true,
}

// leanLocalStoreOracleAnswer is what the model says of the runs that load p.
type leanLocalStoreOracleAnswer struct {
	Cut    bool     `json:"cut"`
	Values []string `json:"values"`
}

// leanLocalStoreOracleReal is a set of values of the model as what a load hands back,
// [the value is nil, false]. A value from outside may be nil or not. A run
// with no bad value from outside has none from outside that is nil, and a
// value that passed a check against nil is no such run.
func leanLocalStoreOracleReal(values []string) (anySet, clean leanOracleSet) {
	anySet, clean = make(leanOracleSet), make(leanOracleSet)
	isNil, val := [2]bool{true, false}, [2]bool{false, false}
	for _, v := range values {
		switch v {
		case "nilC":
			anySet[isNil], clean[isNil] = true, true
		case "nilChecked":
			anySet[isNil] = true
		case "nonNil":
			anySet[val], clean[val] = true, true
		case "unknown":
			anySet[isNil], anySet[val], clean[val] = true, true, true
		default:
			panic("unknown value " + v)
		}
	}

	return anySet, clean
}

func leanLocalStoreOracleModel(raws []json.RawMessage, n int) ([]*leanOracleObserved, bool, error) {
	if len(raws) != n {
		return nil, false, fmt.Errorf("%d answers for %d returns", len(raws), n)
	}
	sets := make([]*leanOracleObserved, n)
	cut := false
	for i, raw := range raws {
		var a leanLocalStoreOracleAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			return nil, false, err
		}
		anySet, clean := leanLocalStoreOracleReal(a.Values)
		sets[i] = &leanOracleObserved{any: anySet, clean: clean}
		cut = cut || a.Cut
	}

	return sets, cut, nil
}

// leanLocalStoreOracleHold says what the choices of a hold are: how many calls the
// code makes whatever the condition (the calls of the literal's first block,
// or the one call that `keep` makes), and whether the model reads it as a
// store where the program stores on a condition.
func leanLocalStoreOracleHold(e leanLocalStoreEvent) (calls int, loose bool) {
	if e.addr {
		return 1, false
	}
	if e.lit == nil {
		return 0, false
	}
	for _, in := range e.lit.Blocks[0].Instrs {
		if c, ok := in.(*ssa.Call); ok {
			if callee := c.Call.StaticCallee(); callee != nil && callee.Parent() == nil && slices.Contains(leanOracleCalls, callee.Name()) {
				calls++
			}
		}
	}

	return calls, len(e.lit.Blocks) > 1 && e.Eff != "keeps"
}

// leanLocalStoreOracleLoose reports whether the model reads a hold of the program as
// a store where the program stores on a condition.
func leanLocalStoreOracleLoose(p *leanLocalStoreProg) bool {
	return p.any(func(_ int, e leanLocalStoreEvent) bool {
		_, loose := leanLocalStoreOracleHold(e)

		return e.K == "hold" && loose
	})
}

// leanLocalStoreOracleCost is how many calls each block of the model makes: those the
// probe read from the SSA of the function, and those of the code that holds
// the address and runs there. A literal that stores on a condition may make
// fewer than the first block's, never fewer than that, so the model's budget
// is the weaker one.
func leanLocalStoreOracleCost(p *leanLocalStoreProg, cost []int) []int {
	out := slices.Clone(cost)
	for b, blk := range p.Blocks {
		for _, e := range blk.Events {
			if e.K == "hold" {
				calls, _ := leanLocalStoreOracleHold(e)
				out[b] += calls
			}
		}
	}

	return out
}

// leanLocalStoreOracleCoarse is the program as the oracle asks the model about it:
// a hold that the program does on a condition stores a value from outside.
func leanLocalStoreOracleCoarse(p *leanLocalStoreProg) *leanLocalStoreProg {
	out := *p
	out.Blocks = make([]leanLocalStoreBlock, len(p.Blocks))
	for b, blk := range p.Blocks {
		out.Blocks[b] = leanLocalStoreBlock{Preds: blk.Preds, Events: slices.Clone(blk.Events)}
		for i, e := range out.Blocks[b].Events {
			if _, loose := leanLocalStoreOracleHold(e); e.K == "hold" && loose {
				out.Blocks[b].Events[i].Eff = "setsOut"
			}
		}
	}

	return &out
}

func leanLocalStoreOracleRequest(_ string, rets []*leanOracleRet, cost []int, budget int) []map[string]any {
	requests := make([]map[string]any, len(rets))
	for i, r := range rets {
		p := r.prog.(*leanLocalStoreProg)
		requests[i] = map[string]any{
			"fn": "localstoreruns", "prog": leanLocalStoreOracleCoarse(p), "cost": leanLocalStoreOracleCost(p, cost),
			"budget": budget, "fuel": leanOracleFuel,
		}
	}

	return requests
}

func TestLocalStoreMatchesRuns(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanLocalStoreWriteSources(t, dir)
	want := make(map[string]bool, len(sources))
	for name := range sources {
		want[name] = true
	}
	sink := &leanLocalStoreSink{packages: make(map[string]*leanLocalStorePackage)}
	infos := make(map[string]*leanOracleFnInfo)
	generated := func(fn *ssa.Function) bool { return fn.Parent() == nil && want[fn.Pkg.Pkg.Path()+"."+fn.Name()] }
	blocks := func(fn *ssa.Function) []*ssa.BasicBlock {
		_, order := leanLocalStoreReachable(fn)

		return order
	}
	analysistest.Run(t, dir, leanOracleProbe("leanoraclels", leanLocalStoreProbe(sink, want), generated, blocks, infos, new(sync.Mutex)), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, _ := leanLocalStoreCollect(t, sink, sources, paths)
	fam := &leanOracleFamily{
		fl: leanLocalStoreOracleFlavor, zero: [2]bool{true, false}, sources: sources, infos: infos,
		rets: make(map[string][]*leanOracleRet), starts: make(map[string]map[string]int),
		request: leanLocalStoreOracleRequest, model: leanLocalStoreOracleModel,
		fixedPkg: "fixed", fixed: leanLocalStoreOracleFixed(), floors: leanLocalStoreOracleFloors, shapes: leanLocalStoreOracleShapes,
		minFunctions: 5000, minSeveral: 539, minDeepened: 1,
	}
	for _, c := range cases {
		key := c.pkg + "." + c.fn
		fam.rets[key] = append(fam.rets[key], &leanOracleRet{
			pkg: c.pkg, fn: c.fn, line: c.line, analyzer: sink.packages[c.pkg].reported[c.pos], prog: c.prog,
			silent: c.prog.Escape == "storesInto" || c.prog.Escape == "addrPassed",
		})
		if leanLocalStoreOracleLoose(c.prog) {
			infos[key].loose, infos[key].checked = true, true
		}
	}
	for _, path := range paths {
		fam.starts[path] = leanOracleStarts(t, dir, path)
	}
	fam.run(t, start)
}

// leanLocalStoreOracleFixed is what the returns of the fixed programs hand back,
// worked out by hand from each program, after the deferred calls ran. The
// functions of leanLocalStoreFixed are named by what the theorem says of them.
func leanLocalStoreOracleFixed() map[string][]leanOracleWant {
	both, val, nilOnly := leanOracleVals("nil", "val"), leanOracleVals("val"), leanOracleVals("nil")
	same := func(s leanOracleSet) leanOracleWant { return leanOracleWant{s, s} }

	return map[string][]leanOracleWant{
		// The literal replaces a nil, and runs after the return statement.
		"EscapeUnsound": {same(val)},
		// keep stores f(), which is nil only when a bad value came from
		// outside.
		"EscapeAddress": {{both, val}},
		// The literal stores nil after the &T{}.
		"EscapedNilMissed": {same(nilOnly)},
		// a is a nil store, and any other arm stores an &T{}.
		"LastStore": {same(both)},
		// a stores an &T{}, and no a leaves the zero.
		"LastKeep": {same(both)},
		// No run passes a nil check of an &T{}.
		"DeadCheck": {same(nilOnly)},
		// c stores x, a value from outside: nil only if a bad one came.
		"LoadOnlyCapture": {same(both)},
		// Every arm stores an &T{}.
		"ArmsKillEntry": {same(val)},
		// A loop that runs no round leaves the zero.
		"LoopLetsEntryReach": {same(both)},
		// The &T{} after the loop kills every nil of it.
		"OverwriteBeforeLoad": {same(val)},
		// q is nil only when a bad value came from outside.
		"OutsideCheckedNil": {{both, val}},
	}
}

// leanLocalStoreOracleNamed reports whether a result is named and a bare return loads
// it after the deferred calls.
func leanLocalStoreOracleNamed(r *leanOracleResult) bool {
	return strings.Contains(r.source, "(p *T) {")
}

// leanLocalStoreOracleHolds says whether code that holds the address runs before the
// load, with one of the effects.
func leanLocalStoreOracleHolds(r *leanOracleResult, effs ...string) bool {
	p := r.ret.prog.(*leanLocalStoreProg)
	for _, e := range p.Blocks[p.Ret].Events[:p.Pos] {
		if e.K == "hold" && slices.Contains(effs, e.Eff) {
			return true
		}
	}

	return false
}

// leanLocalStoreOracleShapes are the shapes of this rule beside the family's.
var leanLocalStoreOracleShapes = []leanOracleShape{
	{"followed, the zero value from constants on a run with no bad value from outside, the analyzer reports", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.silent && r.real.clean[[2]bool{true, false}] && r.ret.analyzer
	}},
	{"not followed, the zero value from constants on a run with no bad value from outside, silent by design", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return r.ret.silent && r.real.clean[[2]bool{true, false}] && !r.ret.analyzer
	}},
	{"a named result, a deferred call stores into it, and the return hands back what it stored", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return leanLocalStoreOracleNamed(r) && leanLocalStoreOracleHolds(r, "setsNil", "setsLit", "setsOut") && len(r.real.any) > 0
	}},
	{"a named result, a deferred call stores a built value, and no run hands back a nil", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return leanLocalStoreOracleNamed(r) && leanLocalStoreOracleHolds(r, "setsLit") && len(r.real.any) > 0 && !r.real.any[[2]bool{true, false}]
	}},
	{"a captured local, return p", func(_ *leanOracleFamily, r *leanOracleResult) bool { return !leanLocalStoreOracleNamed(r) }},
	{"a literal stores into the variable on a condition: only that a run is in the model's list is claimed", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return r.loose
	}},
	{"a call that takes the address stores a value from outside, and the return hands back a nil from outside", func(_ *leanOracleFamily, r *leanOracleResult) bool {
		return r.ret.prog.(*leanLocalStoreProg).Escape == "addrPassed" && r.real.any[[2]bool{true, false}] && !r.real.clean[[2]bool{true, false}]
	}},
}

// leanLocalStoreOracleFloors is how many returns of each shape the test must have
// compared, a quarter of what the generators gave when it was written (1 for
// a shape the generators gave a handful of times).
var leanLocalStoreOracleFloors = map[string]int{
	"no other branch, no run hands back the zero value":                                                     1530,
	"no other branch, the zero value from constants on a run with no bad value from outside":                1318,
	"no other branch, the zero value only when a bad value came from outside":                               1713,
	"no other branch, both the zero value and another":                                                      2077,
	"no other branch, no run reaches the return within the budget":                                          1,
	"other branches, the runs hand back what the model lists":                                               1186,
	"other branches, the model lists more than the runs hand back":                                          203,
	"other branches, the zero value from constants on a run with no bad value from outside":                 491,
	"the exploration of the function ran past the budget":                                                   2939,
	"followed, the zero value from constants on a run with no bad value from outside, the analyzer reports": 1144,
	"not followed, the zero value from constants on a run with no bad value from outside, silent by design": 666,
	"a named result, a deferred call stores into it, and the return hands back what it stored":              2396,
	"a named result, a deferred call stores a built value, and no run hands back a nil":                     845,
	"a captured local, return p": 1137,
	"a literal stores into the variable on a condition: only that a run is in the model's list is claimed":    257,
	"a call that takes the address stores a value from outside, and the return hands back a nil from outside": 1034,
	"a value the model does not follow, so only the runs in the model are held":                               0,
}
