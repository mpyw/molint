//go:build leanmodel

// The oracle of result-zero after the address escapes. It runs the generated
// functions of TestResultZeroEscapeAgreesWithLean on every sequence of choices
// that fits a budget, and holds what each read of the variable sees to the
// states that the Lean run semantics (proof/Molint/ResultZeroEscape/Runs.lean)
// says a run can be in there.
//
// Two texts of one function are kept. The analyzer and the extractor read the
// source, P, and the oracle runs a rewrite of it, P*, that has the same lines
// (leanEscapeStarSteps in resultzero_escape_lean_gen_test.go), so a read or a store
// is the same line in both:
//
//   - each branch is a free choice of the runtime, as the model takes it, and
//     counts against the budget, as the `If` of the model's slot does;
//   - code that runs is a call of the holder, which, once the address is out,
//     may write r with the zero or another value, or leave it. It counts
//     against the budget as the model's `call` and `pass` slots do;
//   - a read goes through rt.Seen, which records the value it really got, and
//     what the harness says of where it came from: the line of the store, whether
//     the address was out then, and whether no code has run since.
//
// So the value read is real, and the three facts about it are the harness's own
// bookkeeping of the model's state. Held to each other:
//
//   - the reads a real run sees are the reads the model lists, and the model
//     lists no more: every branch of P* is a free choice, so no state of the
//     model is out of reach of a real run;
//   - a run that reads the zero of a store, with the address out when it ran and
//     no code since, is a store the analyzer reports, and the analyzer reports
//     no other store of a program that passes Prog.wf, once the budget is large
//     enough;
//   - the fixed programs, whose reads are worked out by hand, are read as they
//     say.
//
// Not run: a function with a `defer` (a deferred call runs at the return, which
// the model puts at the statement), and one that stores r into itself, with
// `copyBack` or a return of r in a function with a named result (the model reads
// the store-back as a store of another value on purpose, and a real self-copy
// keeps what r holds). Their share is logged.
//
//declscope:namespace leanEscape
package internal

import (
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/leanmodel/rt"
)

// leanEscapeOracleBudget is how many choices a run may make: branches, and code
// that runs. leanEscapeOracleDeepBudgets are the budgets that the functions
// whose stores the analyzer reports and no run read, run on after the first.
const leanEscapeOracleBudget = 9

var leanEscapeOracleDeepBudgets = []int{12, 15, 19}

// leanEscapeOracleSkipKinds are the kinds of statement the oracle does not run.
var leanEscapeOracleSkipKinds = []string{"defer", "deferPass", "defer literal"}

var leanEscapeOracleFlavor = &leanOracleFlavor{
	header: leanEscapeStarHeader, mo: true, verbatim: true, esc: true,
	args: "false, 0, nil, T{}, nil",
}

// leanEscapeOracleAnswer is what the Lean model says of the runs of a function.
type leanEscapeOracleAnswer struct {
	Cut   bool `json:"cut"`
	Reads []struct {
		Slot   [2]int  `json:"slot"`
		Zero   bool    `json:"zero"`
		Src    *[2]int `json:"src"`
		SrcOut bool    `json:"srcOut"`
		Quiet  bool    `json:"quiet"`
	} `json:"reads"`
}

// leanEscapeOracleSeen is what a read sees: rt.Read with the line of the read
// and of the store counted from the line of the function.
type leanEscapeOracleSeen = rt.Read

// leanEscapeOracleCase is a function of the oracle, as it was held to the runs.
type leanEscapeOracleCase struct {
	*leanEscapeCase
	// model and real are what the Lean model and the generated program see at
	// the reads of the function.
	model, real map[leanEscapeOracleSeen]bool
	cut         int
	// deepened is whether the function ran on a larger budget than the first.
	deepened bool
}

// leanEscapeOracleModel reads what the model lists, with the lines of the
// function.
func leanEscapeOracleModel(t *testing.T, c *leanEscapeCase, raw json.RawMessage) map[leanEscapeOracleSeen]bool {
	t.Helper()
	var a leanEscapeOracleAnswer
	if err := json.Unmarshal(raw, &a); err != nil {
		t.Fatalf("the Lean model answered %s: %v", raw, err)
	}
	if a.Cut {
		t.Errorf("%s.%s: the Lean search was cut by its fuel", c.pkg, c.name)
	}
	out := make(map[leanEscapeOracleSeen]bool)
	for _, rd := range a.Reads {
		line, ok := c.readLine[rd.Slot]
		if !ok {
			t.Fatalf("%s.%s: the model reads at slot %v, which is no read", c.pkg, c.name, rd.Slot)
		}
		seen := leanEscapeOracleSeen{Line: line - c.start, Zero: rd.Zero, SrcOut: rd.SrcOut, Quiet: rd.Quiet}
		if rd.Src != nil {
			src, ok := c.storeLine[*rd.Src]
			if !ok {
				t.Fatalf("%s.%s: the model says slot %v wrote r, which is no store", c.pkg, c.name, *rd.Src)
			}
			seen.Src = src - c.start
		}
		out[seen] = true
	}

	return out
}

// leanEscapeOracleRound runs the functions on a budget, asks the model the same,
// and returns each function with both.
func leanEscapeOracleRound(t *testing.T, cases []*leanEscapeCase, budget int) []*leanEscapeOracleCase {
	t.Helper()
	byPkg := make(map[string]map[string]string)
	for _, c := range cases {
		if byPkg[c.pkg] == nil {
			byPkg[c.pkg] = make(map[string]string)
		}
		byPkg[c.pkg][c.name] = c.f.star
	}
	var pkgs []leanOraclePackage
	for _, pkg := range slices.Sorted(maps.Keys(byPkg)) {
		pkgs = append(pkgs, leanOraclePackage{name: pkg, funcs: byPkg[pkg]})
	}
	exploreStart := time.Now()
	reports := leanOracleExplore(t, leanEscapeOracleFlavor, pkgs, budget)
	t.Logf("budget %d: the generated programs took %s", budget, time.Since(exploreStart).Round(time.Millisecond))
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{
			"fn": "resultzeroescaperuns", "prog": c.prog, "cost": c.cost,
			"budget": budget, "fuel": leanOracleFuel,
		}
	}
	askStart := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("budget %d: the Lean model took %s for %d functions", budget, time.Since(askStart).Round(time.Millisecond), len(requests))
	out := make([]*leanEscapeOracleCase, len(cases))
	for i, c := range cases {
		rep, ok := reports[c.pkg+"."+c.name]
		if !ok {
			t.Fatalf("%s.%s: the generated program reported nothing", c.pkg, c.name)
		}
		oc := &leanEscapeOracleCase{leanEscapeCase: c, real: make(map[leanEscapeOracleSeen]bool), cut: rep.Cut}
		for _, rd := range rep.Reads {
			oc.real[rd] = true
		}
		oc.model = leanEscapeOracleModel(t, c, answers[i])
		out[i] = oc
	}

	return out
}

// leanEscapeOracleShow lists a set of what reads saw, by line.
func leanEscapeOracleShow(s map[leanEscapeOracleSeen]bool) string {
	var out []string
	for rd := range s {
		out = append(out, fmt.Sprintf("line %d: zero %v, store at line %d, address out %v, no code since %v",
			rd.Line, rd.Zero, rd.Src, rd.SrcOut, rd.Quiet))
	}
	slices.Sort(out)

	return strings.Join(out, "\n  ")
}

// leanEscapeOracleCompare holds what the runs saw to what the model lists. Every
// branch of the oracle's text is a free choice, so the two are equal.
func leanEscapeOracleCompare(t *testing.T, results []*leanEscapeOracleCase) {
	t.Helper()
	bad := 0
	for _, r := range results {
		if maps.Equal(r.real, r.model) {
			continue
		}
		bad++
		if len(r.f.text) < 330 {
			var missing, extra = map[leanEscapeOracleSeen]bool{}, map[leanEscapeOracleSeen]bool{}
			for rd := range r.real {
				if !r.model[rd] {
					extra[rd] = true
				}
			}
			for rd := range r.model {
				if !r.real[rd] {
					missing[rd] = true
				}
			}
			t.Errorf("%s.%s: the runs and the model see different reads (%d runs cut)\nonly the runs:\n  %s\nonly the model:\n  %s\n%s\n%s\n%v %+v",
				r.pkg, r.name, r.cut, leanEscapeOracleShow(extra), leanEscapeOracleShow(missing), r.f.text, r.f.star, r.cost, r.prog.Blocks)
		}
	}
	if bad > 0 {
		t.Errorf("%d of %d functions differ", bad, len(results))
	}
}

// reads reports whether a run saw the zero that the store at slot wrote, with
// the address out when it ran and no code since.
func (r *leanEscapeOracleCase) reads(slot [2]int) bool {
	line := r.storeLine[slot] - r.start
	for rd := range r.real {
		if rd.Zero && rd.Src == line && rd.SrcOut && rd.Quiet {
			return true
		}
	}

	return false
}

// leanOracleEscStores lists the slots of the stores the analyzer reports, and
// of those that no run read, in a function that passes Prog.wf and so has a
// report with no run only because the budget is short.
func (r *leanEscapeOracleCase) unread() [][2]int {
	var out [][2]int
	for slot := range r.stores {
		if r.goReported[slot] && !r.reads(slot) {
			out = append(out, slot)
		}
	}

	return out
}

// leanEscapeOracleAnalyzer holds the analyzer to the runs. A store that a run
// read as the report says is reported (a run is a witness, whatever the
// program). A store that the analyzer reports and no run read is a false
// positive, unless the program fails Prog.wf, or the budget is short.
func leanEscapeOracleAnalyzer(t *testing.T, results []*leanEscapeOracleCase) (pending []*leanEscapeCase) {
	t.Helper()
	bad := 0
	for _, r := range results {
		for _, slot := range slices.SortedFunc(maps.Keys(r.stores), leanEscapeSlotLess) {
			if r.reads(slot) && !r.goReported[slot] {
				bad++
				if bad <= 5 {
					t.Errorf("%s.%s: a run reads the zero that the store at slot %v wrote, after the address was out and with no code since, and the analyzer is silent\n%s",
						r.pkg, r.name, slot, r.f.text)
				}
			}
		}
		if len(r.unread()) > 0 && r.f.wf {
			pending = append(pending, r.leanEscapeCase)
		}
	}
	if bad > 0 {
		t.Errorf("%d stores that a run reads and the analyzer does not report", bad)
	}

	return pending
}

// leanEscapeOracleWant is what a read of a fixed program sees, worked out by
// hand: the value, whether a store wrote it, and what the harness says.
type leanEscapeOracleWant struct {
	zero, store, srcOut, quiet bool
}

// leanEscapeOracleFixed is the programs whose reads are worked out by hand, by
// the statements of the function, with the reads in the order of the source.
// A function ends in `return r`, which is a read. A program has at most one
// store, and a store of another value than the zero calls its constructor, which
// is code that runs.
var leanEscapeOracleFixed = []struct {
	name  string
	body  []string
	reads [][]leanEscapeOracleWant
}{
	// Nothing ran between the store and the read, and the address was out first.
	{"store after hold", []string{"hold", "storeZero"}, [][]leanEscapeOracleWant{
		{{true, true, true, true}},
	}},
	{"store before hold", []string{"storeZero", "hold"}, [][]leanEscapeOracleWant{
		{{true, true, false, true}},
	}},
	// A call may leave r, or write the zero or another value through the address.
	{"call after store", []string{"hold", "storeZero", "call"}, [][]leanEscapeOracleWant{
		{{true, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	{"call with the address in", []string{"hold", "call"}, [][]leanEscapeOracleWant{
		{{true, false, false, false}, {false, false, false, false}},
	}},
	// A call that the address is not out for leaves r.
	{"call before hold", []string{"storeZero", "call", "hold"}, [][]leanEscapeOracleWant{
		{{true, true, false, false}},
	}},
	{"pass", []string{"pass"}, [][]leanEscapeOracleWant{
		{{true, false, false, false}, {false, false, false, false}},
	}},
	{"two reads", []string{"hold", "storeZero", "read", "call"}, [][]leanEscapeOracleWant{
		{{true, true, true, true}},
		{{true, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	// A store of another value is read as it is, and a later call may undo it.
	{"another value", []string{"hold", "storeOk", "read", "call"}, [][]leanEscapeOracleWant{
		{{false, true, true, true}},
		{{false, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	// Code that only loads leaves the address where it was.
	{"a closure that loads", []string{"hold", "storeZero", "loadClosure"}, [][]leanEscapeOracleWant{
		{{true, true, true, true}},
	}},
}

// leanEscapeOracleFixedFuncs is the fixed programs as generated functions. The
// package of them is the last.
func leanEscapeOracleFixedFuncs() []leanEscapeFunc {
	var out []leanEscapeFunc
	for _, fx := range leanEscapeOracleFixed {
		var body []leanEscapeNode
		for _, k := range fx.body {
			body = append(body, leanEscapeStep(k))
		}
		name := fmt.Sprintf("RZ%d", len(out))
		text, star, kinds := leanEscapeFuncText(name, body, false, false, "")
		out = append(out, leanEscapeFunc{name: name, family: "fixed", text: text, star: star, kinds: kinds, wf: true})
	}

	return out
}

// leanEscapeOracleCheckFixed holds what the runs of each fixed program saw to what
// is worked out by hand.
func leanEscapeOracleCheckFixed(t *testing.T, results []*leanEscapeOracleCase) {
	t.Helper()
	got := make(map[string]*leanEscapeOracleCase)
	for _, r := range results {
		if r.f.family == "fixed" {
			got[r.name] = r
		}
	}
	for i, fx := range leanEscapeOracleFixed {
		r := got[fmt.Sprintf("RZ%d", i)]
		if r == nil {
			t.Errorf("fixed program %q was not run", fx.name)

			continue
		}
		var lines []int
		for rd := range r.real {
			if !slices.Contains(lines, rd.Line) {
				lines = append(lines, rd.Line)
			}
		}
		slices.Sort(lines)
		if len(lines) != len(fx.reads) {
			t.Errorf("fixed program %q: reads on %d lines, want %d\n%s", fx.name, len(lines), len(fx.reads), leanEscapeOracleShow(r.real))

			continue
		}
		for j, want := range fx.reads {
			saw := make(map[leanEscapeOracleWant]bool)
			for rd := range r.real {
				if rd.Line == lines[j] {
					saw[leanEscapeOracleWant{rd.Zero, rd.Src != 0, rd.SrcOut, rd.Quiet}] = true
				}
			}
			if !maps.Equal(saw, leanEscapeOracleSet(want)) {
				t.Errorf("fixed program %q, read %d: the runs saw %v, want %v", fx.name, j+1, saw, want)
			}
		}
	}
}

func leanEscapeOracleSet(ws []leanEscapeOracleWant) map[leanEscapeOracleWant]bool {
	out := make(map[leanEscapeOracleWant]bool)
	for _, w := range ws {
		out[w] = true
	}

	return out
}

// leanEscapeOracleMaxUndecided is how many functions the analyzer reports a store
// of where no run on the largest budget read the zero of it, in a program that
// passes Prog.wf: loops whose reported run is longer than the budget.
const leanEscapeOracleMaxUndecided = 0

func TestResultZeroEscapeMatchesRuns(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	leanEscapeSetup(t, dir)
	pkgs := leanEscapePackages(leanEscapeRandomPackages, leanEscapePerPackage)
	pkgs = append(pkgs, leanEscapeOracleFixedFuncs())
	funcs, paths := leanEscapeWriteSources(t, dir, pkgs)
	sink := &leanEscapeSink{packages: make(map[string]*leanEscapePackage)}
	analysistest.Run(t, dir, leanEscapeProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	all, skipped := leanEscapeCollect(t, sink, funcs, paths)
	var cases []*leanEscapeCase
	notRun := make(map[string]int)
	for _, c := range all {
		c.goReported = make(map[[2]int]bool)
		for slot, pos := range c.stores {
			c.goReported[slot] = sink.packages[c.pkg].reported[pos]
		}
		switch {
		case c.f.star == "":
			notRun["a function with no text of its own for the oracle"]++
		case c.usesAny(leanEscapeOracleSkipKinds...):
			notRun["a function with a defer"]++
		case c.selfCopy:
			notRun["a function that stores r into itself"]++
		default:
			if strings.Count(c.f.star, "\n") != strings.Count(c.f.text, "\n") {
				t.Fatalf("%s.%s: the text of the oracle has other lines than the source\n%s\n%s", c.pkg, c.name, c.f.text, c.f.star)
			}
			cases = append(cases, c)
		}
	}
	for _, why := range slices.Sorted(maps.Keys(notRun)) {
		t.Logf("not run %5d: %s", notRun[why], why)
	}
	for _, why := range slices.Sorted(maps.Keys(skipped)) {
		t.Logf("outside the model %5d: %s", skipped[why], why)
	}

	results := leanEscapeOracleRound(t, cases, leanEscapeOracleBudget)
	leanEscapeOracleCompare(t, results)
	leanEscapeOracleCheckFixed(t, results)
	if t.Failed() {
		return
	}
	pending := leanEscapeOracleAnalyzer(t, results)
	deepened := len(pending)
	for _, r := range results {
		r.deepened = slices.Contains(pending, r.leanEscapeCase)
	}
	budget := leanEscapeOracleBudget
	for _, budget = range leanEscapeOracleDeepBudgets {
		if len(pending) == 0 {
			break
		}
		deep := leanEscapeOracleRound(t, pending, budget)
		leanEscapeOracleCompare(t, deep)
		pending = leanEscapeOracleAnalyzer(t, deep)
	}
	for _, c := range pending {
		t.Logf("%s.%s: the analyzer reports a store and no run on %d choices reads its zero\n%s", c.pkg, c.name, budget, c.f.text)
	}
	if len(pending) > leanEscapeOracleMaxUndecided {
		t.Errorf("%d functions are undecided on %d choices, want at most %d", len(pending), budget, leanEscapeOracleMaxUndecided)
	}
	t.Logf("%d functions needed more than %d choices to read the zero the analyzer reports", deepened, leanEscapeOracleBudget)
	leanEscapeOracleFloors(t, results)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}
