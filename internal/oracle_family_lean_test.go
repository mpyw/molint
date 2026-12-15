//go:build leanmodel

// What the oracle tests of the rules share. A family is the generated
// functions of one differential test, with what the probe read of each: its
// returns, the calls its blocks make, whether it branches on anything but a
// choice. A round runs the functions on a budget of calls, asks the Lean model
// the values of the same runs, and pairs the two for each return. The checks
// of a family are the same, and are written here once:
//
//   - the runs of a program are runs of its graph, so what a run hands back is
//     in what the model lists (the model misses no behaviour);
//   - a program that branches on nothing but a choice has no run that the
//     model has and the program has not, so the two are equal. With another
//     branch, the model takes either side of a branch that no value it reads
//     decides, so it may list a value that no run hands back
//     (`correlated_unsound`);
//   - so a return that hands back the zero value with the bad second result
//     from constants, on a run that took no bad value from outside, is a return
//     the analyzer reports. And with no other branch, the analyzer reports
//     exactly those, once the budget is large enough.
//
// What the oracle of each rule calls is marked shared.
//
//declscope:namespace leanOracle
package internal

import (
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/leanmodel"
)

// leanOracleRet is one return of a generated function that the model reads.
//
//declscope:shared
type leanOracleRet struct {
	pkg, fn string
	// line is the line of the return in the generated file.
	line int
	// analyzer is whether the analyzer reports the return.
	analyzer bool
	// coarse is whether the model reads a value it does not follow and calls
	// it unknown, as the loads of a variable whose address escapes. Such a
	// value can be anything, so only what a run hands back being in the
	// model's list holds there, and the analyzer is silent by design.
	coarse bool
	// prog is what the family sends the Lean model for the return.
	prog any
	// silent is whether the analyzer says nothing there by design, so that a
	// run that hands back the zero value from constants is no report to
	// expect.
	silent bool
}

// leanOracleResult is one return, as it was held to the real runs.
//
//declscope:shared
type leanOracleResult struct {
	ret *leanOracleRet
	// model and real are what the Lean model and the generated program hand
	// back.
	model, real *leanOracleObserved
	// checked is whether the function branches on anything but a choice.
	//
	//declscope:private
	checked bool
	// loose is whether the model reads some code of the function as a store
	// where the program stores on a condition. The model lists what any run
	// can hand back, and only that real is in it is claimed (any, not clean).
	loose bool
	// cut is how many runs of the function ran past the budget.
	//
	//declscope:private
	cut    int
	source string
	// line is the line of the return counted from its function's first.
	//
	//declscope:private
	line int
}

// leanOracleFamily is the generated functions of one differential test.
//
//declscope:shared
type leanOracleFamily struct {
	fl *leanOracleFlavor
	// zero is what a return hands back when it is what the rule reports: the
	// zero value, with the bad second result if there is one.
	zero    [2]bool
	sources map[string]string
	// rets lists the returns of each function by "package.function", in the
	// order of the source.
	rets   map[string][]*leanOracleRet
	infos  map[string]*leanOracleFnInfo
	starts map[string]map[string]int
	// request is the questions to the Lean model about a function on a
	// budget.
	request func(name string, rets []*leanOracleRet, cost []int, budget int) []map[string]any
	// model reads the answers: what each of the n returns of the function can
	// hand back.
	model func(raws []json.RawMessage, n int) (sets []*leanOracleObserved, cut bool, err error)
	// fixedPkg is the package of the fixed programs, and fixed what each of
	// their returns hands back, worked out by hand.
	fixedPkg string
	fixed    map[string][]leanOracleWant
	// floors is how many returns of each shape at least (leanOracleShapes).
	floors map[string]int
	// minFunctions, minSeveral and minDeepened are the floors on the
	// functions run, on those with several returns, and on those that needed
	// more calls than the first budget.
	minFunctions, minSeveral, minDeepened int
	// shapes are the shapes of this family beside leanOracleShapes, with floors
	// in floors.
	shapes []leanOracleShape
	// maxUndecided is how many functions the analyzer reports where no run
	// within the largest budget hands back the zero value from constants.
	// Those stay held to the model only, and the budget is what is short.
	maxUndecided int
	// wfFn is the command of the Lean model that answers whether a program
	// passes Prog.wf, with "wf" in its answer.
	wfFn string
}

// leanOracleFnInfo is what the probe reads of a function beyond its returns.
//
//declscope:shared
type leanOracleFnInfo struct {
	// cost is how many calls each block makes.
	//
	//declscope:private
	cost []int
	// checked is whether the function branches on anything but `cond()`.
	checked bool
	// loose is set by a family whose model is coarser than the program on
	// purpose (see leanOracleResult).
	loose bool
}

// leanOracleCalls are the calls of the generated headers that are choices.
//
//declscope:shared
var leanOracleCalls = []string{"cond", "f", "g", "h"}

// leanOracleRead reads the calls and the branches of fn from its SSA. blocks
// lists the blocks the model has, in its order, and the default is all of
// them.
func leanOracleRead(fn *ssa.Function, blocks []*ssa.BasicBlock) *leanOracleFnInfo {
	if blocks == nil {
		blocks = fn.Blocks
	}
	info := &leanOracleFnInfo{cost: make([]int, len(blocks))}
	for i, b := range blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Call:
				callee := in.Call.StaticCallee()
				if callee != nil && callee.Parent() == nil && callee.Pkg == fn.Pkg && slices.Contains(leanOracleCalls, callee.Name()) {
					info.cost[i]++
				}
			case *ssa.If:
				// A branch on anything but the choice sources `cond()` may relate
				// to another branch or to a value, which the model leaves free.
				if call, ok := in.Cond.(*ssa.Call); !ok || call.Call.StaticCallee() == nil || call.Call.StaticCallee().Name() != "cond" {
					info.checked = true
				}
			}
		}
	}

	return info
}

// leanOracleProbe is the probe of a differential test, which also reads the
// calls of each generated function. inner is the probe of the test, and
// generated says which functions it reads.
//
//declscope:shared
func leanOracleProbe(name string, inner *analysis.Analyzer, generated func(*ssa.Function) bool,
	blocks func(*ssa.Function) []*ssa.BasicBlock, infos map[string]*leanOracleFnInfo, mu *sync.Mutex,
) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     name,
		Doc:      "reads the calls of generated functions, and runs the probe of the differential test",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			if _, err := inner.Run(pass); err != nil {
				return nil, err
			}
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			mu.Lock()
			defer mu.Unlock()
			for _, fn := range info.SrcFuncs {
				if generated(fn) {
					var bs []*ssa.BasicBlock
					if blocks != nil {
						bs = blocks(fn)
					}
					infos[pass.Pkg.Path()+"."+fn.Name()] = leanOracleRead(fn, bs)
				}
			}

			return nil, nil
		},
	}
}

// leanOracleWant is what the returns of a fixed program hand back, worked out
// by hand: with a zero value that may come from outside, and with none.
//
//declscope:shared
type leanOracleWant struct{ any, clean leanOracleSet }

// leanOracleSubset reports whether every member of a is in b.
//
//declscope:shared
func leanOracleSubset(a, b leanOracleSet) bool {
	for k := range a {
		if !b[k] {
			return false
		}
	}

	return true
}

//declscope:shared
func leanOracleShow(s leanOracleSet) string {
	var out []string
	for k := range s {
		out = append(out, fmt.Sprint(k))
	}
	slices.Sort(out)

	return fmt.Sprint(out)
}

// run is the test: the first budget on every function, the larger budgets on
// those where the analyzer reports and no run has handed back the zero value
// yet, the fixed programs, and the floors.
//
//declscope:shared
func (fam *leanOracleFamily) run(t *testing.T, start time.Time) {
	t.Helper()
	names := slices.Sorted(maps.Keys(fam.rets))
	results := fam.round(t, names, leanOracleBudget)
	fam.compare(t, results)
	if t.Failed() {
		// A difference on the first budget: the larger budgets would only run
		// the functions that the analyzer reports for a longer time.
		return
	}

	// The analyzer judges every run, and a run may be longer than the budget.
	// The functions with no other branch, where the analyzer reports and no run
	// within the budget hands back the zero value from constants, run again on
	// larger budgets, and there the analyzer is held to the runs.
	pending := fam.pending(results)
	deepened := len(pending)
	last := results
	for _, budget := range leanOracleDeepBudgets {
		if len(pending) == 0 {
			break
		}
		deep := fam.round(t, slices.Sorted(maps.Keys(pending)), budget)
		fam.compare(t, deep)
		pending = fam.pending(deep)
		last = deep
	}
	// A report with no run is a false positive, unless the program is outside
	// the class the theorems cover (it fails Prog.wf), or its runs are longer
	// than the budget. The first is the model's own answer, and the second is
	// what maxUndecided counts.
	undecided := 0
	for _, name := range slices.Sorted(maps.Keys(pending)) {
		if why := fam.excused(t, name, last); why != "" {
			t.Logf("%s: the analyzer reports, and no run on %d calls hands back the zero value from constants: %s",
				name, leanOracleDeepBudgets[len(leanOracleDeepBudgets)-1], why)

			continue
		}
		undecided++
		t.Logf("%s: the analyzer reports, and no run on %d calls hands back the zero value from constants, and the program passes Prog.wf\n%s",
			name, leanOracleDeepBudgets[len(leanOracleDeepBudgets)-1], fam.sources[name])
	}
	if undecided > fam.maxUndecided {
		t.Errorf("%d functions are undecided on %d calls, want at most %d", undecided,
			leanOracleDeepBudgets[len(leanOracleDeepBudgets)-1], fam.maxUndecided)
	}
	t.Logf("%d functions needed more than %d calls to hand back the zero value the analyzer reports", deepened, leanOracleBudget)

	fam.checkFixed(t, results)
	fam.checkFloors(t, results, deepened)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// round runs the functions on the budget of calls, asks the Lean model the
// values of their returns on the same budget, and pairs the two.
func (fam *leanOracleFamily) round(t *testing.T, names []string, budget int) []*leanOracleResult {
	t.Helper()
	byPkg := make(map[string]map[string]string)
	for _, name := range names {
		pkg, fn, _ := strings.Cut(name, ".")
		if byPkg[pkg] == nil {
			byPkg[pkg] = make(map[string]string)
		}
		byPkg[pkg][fn] = fam.sources[name]
	}
	var pkgs []leanOraclePackage
	for _, pkg := range slices.Sorted(maps.Keys(byPkg)) {
		pkgs = append(pkgs, leanOraclePackage{name: pkg, funcs: byPkg[pkg]})
	}
	exploreStart := time.Now()
	reports := leanOracleExplore(t, fam.fl, pkgs, budget)
	t.Logf("budget %d: the generated programs took %s", budget, time.Since(exploreStart).Round(time.Millisecond))

	var requests []map[string]any
	var counts []int
	for _, name := range names {
		rs := fam.request(name, fam.rets[name], fam.infos[name].cost, budget)
		requests = append(requests, rs...)
		counts = append(counts, len(rs))
	}
	askStart := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("budget %d: the Lean model took %s for %d questions", budget, time.Since(askStart).Round(time.Millisecond), len(requests))
	var results []*leanOracleResult
	next := 0
	for i, name := range names {
		raws := answers[next : next+counts[i]]
		next += counts[i]
		sets, cut, err := fam.model(raws, len(fam.rets[name]))
		if err != nil {
			t.Fatalf("%s: the Lean model answered %s: %v", name, raws, err)
		}
		if cut {
			t.Errorf("%s: the Lean search was cut by its fuel", name)
		}
		rep, ok := reports[name]
		if !ok {
			t.Fatalf("%s: the generated program reported nothing", name)
		}
		for j, r := range fam.rets[name] {
			line := r.line - fam.starts[r.pkg][r.fn]
			results = append(results, &leanOracleResult{
				ret: r, model: sets[j], real: leanOracleObserve(rep, line), checked: fam.infos[name].checked, loose: fam.infos[name].loose,
				cut: rep.Cut, source: fam.sources[name], line: line,
			})
		}
	}

	return results
}

// excused says why a function that the analyzer reports, with no run that
// hands back the zero value, is no false positive of the rules the theorems
// cover: the Lean model says that the program of each such return fails
// Prog.wf, so the soundness theorem does not apply to it. It is empty when
// some such return passes, or when the family has no check to ask.
func (fam *leanOracleFamily) excused(t *testing.T, name string, results []*leanOracleResult) string {
	t.Helper()
	if fam.wfFn == "" {
		return ""
	}
	var requests []map[string]any
	for _, r := range results {
		if r.ret.pkg+"."+r.ret.fn == name && !r.checked && !r.ret.coarse && r.ret.analyzer && !r.real.clean[fam.zero] {
			requests = append(requests, map[string]any{"fn": fam.wfFn, "prog": r.ret.prog})
		}
	}
	for _, raw := range leanmodel.Ask(t, requests) {
		var a struct {
			Wf bool `json:"wf"`
		}
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		if a.Wf {
			return ""
		}
	}

	return "the program fails Prog.wf"
}

// pending lists the functions with no other branch where the analyzer
// reports a return and no run hands back the zero value from constants
// there.
func (fam *leanOracleFamily) pending(results []*leanOracleResult) map[string]bool {
	pending := make(map[string]bool)
	for _, r := range results {
		if !r.checked && !r.ret.coarse && r.ret.analyzer && !r.real.clean[fam.zero] {
			pending[r.ret.pkg+"."+r.ret.fn] = true
		}
	}

	return pending
}

// compare holds what each return hands back to what the model says it can.
func (fam *leanOracleFamily) compare(t *testing.T, results []*leanOracleResult) {
	t.Helper()
	bad := 0
	fail := func(r *leanOracleResult, format string, args ...any) {
		bad++
		if bad <= 8 {
			t.Errorf("%s.%s, line %d: %s\nmodel %s / %s, runs %s / %s\n%s", r.ret.pkg, r.ret.fn, r.ret.line, fmt.Sprintf(format, args...),
				leanOracleShow(r.model.any), leanOracleShow(r.model.clean), leanOracleShow(r.real.any), leanOracleShow(r.real.clean), r.source)
		}
	}
	for _, r := range results {
		if !leanOracleSubset(r.real.any, r.model.any) {
			fail(r, "a run hands back %s, and the model lists %s", leanOracleShow(r.real.any), leanOracleShow(r.model.any))
		}
		if r.ret.coarse {
			continue
		}
		if !r.loose && !leanOracleSubset(r.real.clean, r.model.clean) {
			fail(r, "a run with no bad value from outside hands back %s, and the model lists %s",
				leanOracleShow(r.real.clean), leanOracleShow(r.model.clean))
		}
		if !r.checked {
			if !leanOracleSubset(r.model.any, r.real.any) {
				fail(r, "the model lists %s, and the runs hand back %s", leanOracleShow(r.model.any), leanOracleShow(r.real.any))
			}
			if !leanOracleSubset(r.model.clean, r.real.clean) {
				fail(r, "the model lists %s for the runs with no bad value from outside, and they hand back %s",
					leanOracleShow(r.model.clean), leanOracleShow(r.real.clean))
			}
		}
		if r.real.clean[fam.zero] && !r.ret.analyzer && !r.ret.silent {
			fail(r, "a run hands back the zero value from constants, and the analyzer is silent")
		}
	}
	if bad > 0 {
		t.Errorf("%d differences", bad)
	}
}

// checkFixed holds the real runs of the fixed programs to what each return
// hands back, worked out by hand from the program. These have branches on a
// variable, where the Lean model is coarser than the program, so what the
// runs do is stated here and not read off the model.
func (fam *leanOracleFamily) checkFixed(t *testing.T, results []*leanOracleResult) {
	t.Helper()
	got := make(map[string][]*leanOracleResult)
	for _, r := range results {
		if r.ret.pkg == fam.fixedPkg {
			got[r.ret.fn] = append(got[r.ret.fn], r)
		}
	}
	for fn, wants := range fam.fixed {
		rs := got[fn]
		slices.SortFunc(rs, func(a, b *leanOracleResult) int { return a.line - b.line })
		if len(rs) != len(wants) {
			t.Errorf("%s: %d returns, want %d", fn, len(rs), len(wants))

			continue
		}
		for i, w := range wants {
			if !maps.Equal(rs[i].real.any, w.any) || !maps.Equal(rs[i].real.clean, w.clean) {
				t.Errorf("%s, return %d: the runs hand back %s (with no bad value from outside, %s), want %s (%s)", fn, i+1,
					leanOracleShow(rs[i].real.any), leanOracleShow(rs[i].real.clean), leanOracleShow(w.any), leanOracleShow(w.clean))
			}
		}
	}
}

// leanOracleShape is a kind of return the oracle must have compared. A
// family says how many at least.
//
//declscope:shared
type leanOracleShape struct {
	name string
	has  func(fam *leanOracleFamily, r *leanOracleResult) bool
}

var leanOracleShapes = []leanOracleShape{
	{"no other branch, no run hands back the zero value", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && !r.checked && len(r.real.any) > 0 && !r.real.any[fam.zero]
	}},
	{"no other branch, the zero value from constants on a run with no bad value from outside", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && !r.checked && r.real.clean[fam.zero]
	}},
	{"no other branch, the zero value only when a bad value came from outside", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && !r.checked && r.real.any[fam.zero] && !r.real.clean[fam.zero]
	}},
	{"no other branch, both the zero value and another", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && !r.checked && r.real.any[fam.zero] && len(r.real.any) > 1
	}},
	{"no other branch, no run reaches the return within the budget", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && !r.checked && len(r.real.any) == 0
	}},
	{"other branches, the runs hand back what the model lists", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && r.checked && leanOracleSubset(r.model.any, r.real.any) && leanOracleSubset(r.model.clean, r.real.clean)
	}},
	{"other branches, the model lists more than the runs hand back", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && r.checked && (!leanOracleSubset(r.model.any, r.real.any) || !leanOracleSubset(r.model.clean, r.real.clean))
	}},
	{"other branches, the zero value from constants on a run with no bad value from outside", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return !r.ret.coarse && r.checked && r.real.clean[fam.zero]
	}},
	{"the exploration of the function ran past the budget", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return r.cut > 0
	}},
	{"a value the model does not follow, so only the runs in the model are held", func(fam *leanOracleFamily, r *leanOracleResult) bool {
		return r.ret.coarse
	}},
}

// checkFloors fails the test when a shape that must be compared was not, and
// logs how many there were of each.
func (fam *leanOracleFamily) checkFloors(t *testing.T, results []*leanOracleResult, deepened int) {
	t.Helper()
	counts := make(map[string]int)
	perFunc := make(map[string]int)
	for _, r := range results {
		perFunc[r.ret.pkg+"."+r.ret.fn]++
		for _, s := range slices.Concat(leanOracleShapes, fam.shapes) {
			if s.has(fam, r) {
				counts[s.name]++
			}
		}
	}
	several := 0
	for _, n := range perFunc {
		if n > 1 {
			several++
		}
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-92s %6d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d, want at least %d", name, n, min)
		}
	}
	floor("function", len(perFunc), fam.minFunctions)
	floor("function with several returns", several, fam.minSeveral)
	floor("function that needs more calls than the first budget", deepened, fam.minDeepened)
	for _, s := range slices.Concat(leanOracleShapes, fam.shapes) {
		min, ok := fam.floors[s.name]
		if !ok {
			t.Fatalf("no floor for the shape %q", s.name)
		}
		floor(s.name, counts[s.name], min)
	}
}
