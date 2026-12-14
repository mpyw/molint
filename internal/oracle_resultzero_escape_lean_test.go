//go:build leanmodel

// The oracle of result-zero after the address escapes. It runs the generated
// functions of TestResultZeroEscapeAgreesWithLean on every sequence of choices
// that fits a budget, and holds what each read of the variable sees to the
// states that the Lean run semantics (proof/Molint/ResultZeroEscape/Runs.lean)
// says a run can be in there.
//
// Two texts of one function are kept. The analyzer and the extractor read the
// source, P, and the oracle runs a rewrite of it, P*, that has the same lines
// (leanEscStarSteps in resultzero_escape_lean_gen_test.go), so a read or a store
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
//declscope:namespace leanOracle
package internal

import (
	"encoding/json"
	"fmt"
	"maps"
	"slices"
	"strings"
	"testing"
	"time"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/leanmodel/rt"

	"golang.org/x/tools/go/analysis/analysistest"
)

// leanOracleEscBudget is how many choices a run may make: branches, and code
// that runs. leanOracleEscDeepBudgets are the budgets that the functions
// whose stores the analyzer reports and no run read, run on after the first.
const leanOracleEscBudget = 9

var leanOracleEscDeepBudgets = []int{12, 15, 19}

// leanOracleEscSkipKinds are the kinds of statement the oracle does not run.
var leanOracleEscSkipKinds = []string{"defer", "deferPass", "defer literal"}

var leanOracleEscFlavor = &leanOracleFlavor{
	header: leanEscStarHeader, mo: true, verbatim: true, esc: true,
	args: "false, 0, nil, T{}, nil",
}

// leanOracleEscAnswer is what the Lean model says of the runs of a function.
type leanOracleEscAnswer struct {
	Cut   bool `json:"cut"`
	Reads []struct {
		Slot   [2]int  `json:"slot"`
		Zero   bool    `json:"zero"`
		Src    *[2]int `json:"src"`
		SrcOut bool    `json:"srcOut"`
		Quiet  bool    `json:"quiet"`
	} `json:"reads"`
}

// leanOracleEscSeen is what a read sees: rt.Read with the line of the read
// and of the store counted from the line of the function.
type leanOracleEscSeen = rt.Read

// leanOracleEscCase is a function of the oracle, as it was held to the runs.
type leanOracleEscCase struct {
	*leanEscCase
	// model and real are what the Lean model and the generated program see at
	// the reads of the function.
	model, real map[leanOracleEscSeen]bool
	cut         int
	// deepened is whether the function ran on a larger budget than the first.
	deepened bool
}

// leanOracleEscModel reads what the model lists, with the lines of the
// function.
func leanOracleEscModel(t *testing.T, c *leanEscCase, raw json.RawMessage) map[leanOracleEscSeen]bool {
	t.Helper()
	var a leanOracleEscAnswer
	if err := json.Unmarshal(raw, &a); err != nil {
		t.Fatalf("the Lean model answered %s: %v", raw, err)
	}
	if a.Cut {
		t.Errorf("%s.%s: the Lean search was cut by its fuel", c.pkg, c.name)
	}
	out := make(map[leanOracleEscSeen]bool)
	for _, rd := range a.Reads {
		line, ok := c.readLine[rd.Slot]
		if !ok {
			t.Fatalf("%s.%s: the model reads at slot %v, which is no read", c.pkg, c.name, rd.Slot)
		}
		seen := leanOracleEscSeen{Line: line - c.start, Zero: rd.Zero, SrcOut: rd.SrcOut, Quiet: rd.Quiet}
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

// leanOracleEscRound runs the functions on a budget, asks the model the same,
// and returns each function with both.
func leanOracleEscRound(t *testing.T, cases []*leanEscCase, budget int) []*leanOracleEscCase {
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
	reports := leanOracleExplore(t, leanOracleEscFlavor, pkgs, budget)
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
	out := make([]*leanOracleEscCase, len(cases))
	for i, c := range cases {
		rep, ok := reports[c.pkg+"."+c.name]
		if !ok {
			t.Fatalf("%s.%s: the generated program reported nothing", c.pkg, c.name)
		}
		oc := &leanOracleEscCase{leanEscCase: c, real: make(map[leanOracleEscSeen]bool), cut: rep.Cut}
		for _, rd := range rep.Reads {
			oc.real[rd] = true
		}
		oc.model = leanOracleEscModel(t, c, answers[i])
		out[i] = oc
	}

	return out
}

// leanOracleEscShow lists a set of what reads saw, by line.
func leanOracleEscShow(s map[leanOracleEscSeen]bool) string {
	var out []string
	for rd := range s {
		out = append(out, fmt.Sprintf("line %d: zero %v, store at line %d, address out %v, no code since %v",
			rd.Line, rd.Zero, rd.Src, rd.SrcOut, rd.Quiet))
	}
	slices.Sort(out)

	return strings.Join(out, "\n  ")
}

// leanOracleEscCompare holds what the runs saw to what the model lists. Every
// branch of the oracle's text is a free choice, so the two are equal.
func leanOracleEscCompare(t *testing.T, results []*leanOracleEscCase) {
	t.Helper()
	bad := 0
	for _, r := range results {
		if maps.Equal(r.real, r.model) {
			continue
		}
		bad++
		if len(r.f.text) < 330 {
			var missing, extra = map[leanOracleEscSeen]bool{}, map[leanOracleEscSeen]bool{}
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
				r.pkg, r.name, r.cut, leanOracleEscShow(extra), leanOracleEscShow(missing), r.f.text, r.f.star, r.cost, r.prog.Blocks)
		}
	}
	if bad > 0 {
		t.Errorf("%d of %d functions differ", bad, len(results))
	}
}

// reads reports whether a run saw the zero that the store at slot wrote, with
// the address out when it ran and no code since.
func (r *leanOracleEscCase) reads(slot [2]int) bool {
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
func (r *leanOracleEscCase) unread() [][2]int {
	var out [][2]int
	for slot := range r.stores {
		if r.goReported[slot] && !r.reads(slot) {
			out = append(out, slot)
		}
	}

	return out
}

// leanOracleEscAnalyzer holds the analyzer to the runs. A store that a run
// read as the report says is reported (a run is a witness, whatever the
// program). A store that the analyzer reports and no run read is a false
// positive, unless the program fails Prog.wf, or the budget is short.
func leanOracleEscAnalyzer(t *testing.T, results []*leanOracleEscCase) (pending []*leanEscCase) {
	t.Helper()
	bad := 0
	for _, r := range results {
		for _, slot := range slices.SortedFunc(maps.Keys(r.stores), leanEscSlotLess) {
			if r.reads(slot) && !r.goReported[slot] {
				bad++
				if bad <= 5 {
					t.Errorf("%s.%s: a run reads the zero that the store at slot %v wrote, after the address was out and with no code since, and the analyzer is silent\n%s",
						r.pkg, r.name, slot, r.f.text)
				}
			}
		}
		if len(r.unread()) > 0 && r.f.wf {
			pending = append(pending, r.leanEscCase)
		}
	}
	if bad > 0 {
		t.Errorf("%d stores that a run reads and the analyzer does not report", bad)
	}

	return pending
}

// leanOracleEscWant is what a read of a fixed program sees, worked out by
// hand: the value, whether a store wrote it, and what the harness says.
type leanOracleEscWant struct {
	zero, store, srcOut, quiet bool
}

// leanOracleEscFixed is the programs whose reads are worked out by hand, by
// the statements of the function, with the reads in the order of the source.
// A function ends in `return r`, which is a read. A program has at most one
// store, and a store of another value than the zero calls its constructor, which
// is code that runs.
var leanOracleEscFixed = []struct {
	name  string
	body  []string
	reads [][]leanOracleEscWant
}{
	// Nothing ran between the store and the read, and the address was out first.
	{"store after hold", []string{"hold", "storeZero"}, [][]leanOracleEscWant{
		{{true, true, true, true}},
	}},
	{"store before hold", []string{"storeZero", "hold"}, [][]leanOracleEscWant{
		{{true, true, false, true}},
	}},
	// A call may leave r, or write the zero or another value through the address.
	{"call after store", []string{"hold", "storeZero", "call"}, [][]leanOracleEscWant{
		{{true, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	{"call with the address in", []string{"hold", "call"}, [][]leanOracleEscWant{
		{{true, false, false, false}, {false, false, false, false}},
	}},
	// A call that the address is not out for leaves r.
	{"call before hold", []string{"storeZero", "call", "hold"}, [][]leanOracleEscWant{
		{{true, true, false, false}},
	}},
	{"pass", []string{"pass"}, [][]leanOracleEscWant{
		{{true, false, false, false}, {false, false, false, false}},
	}},
	{"two reads", []string{"hold", "storeZero", "read", "call"}, [][]leanOracleEscWant{
		{{true, true, true, true}},
		{{true, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	// A store of another value is read as it is, and a later call may undo it.
	{"another value", []string{"hold", "storeOk", "read", "call"}, [][]leanOracleEscWant{
		{{false, true, true, true}},
		{{false, true, true, false}, {true, false, true, false}, {false, false, true, false}},
	}},
	// Code that only loads leaves the address where it was.
	{"a closure that loads", []string{"hold", "storeZero", "loadClosure"}, [][]leanOracleEscWant{
		{{true, true, true, true}},
	}},
}

// leanOracleEscFixedFuncs is the fixed programs as generated functions. The
// package of them is the last.
func leanOracleEscFixedFuncs() []leanEscFunc {
	var out []leanEscFunc
	for _, fx := range leanOracleEscFixed {
		var body []leanEscNode
		for _, k := range fx.body {
			body = append(body, leanEscStep(k))
		}
		name := fmt.Sprintf("RZ%d", len(out))
		text, star, kinds := leanEscFuncText(name, body, false, false, "")
		out = append(out, leanEscFunc{name: name, family: "fixed", text: text, star: star, kinds: kinds, wf: true})
	}

	return out
}

// leanOracleEscCheckFixed holds what the runs of each fixed program saw to what
// is worked out by hand.
func leanOracleEscCheckFixed(t *testing.T, results []*leanOracleEscCase) {
	t.Helper()
	got := make(map[string]*leanOracleEscCase)
	for _, r := range results {
		if r.f.family == "fixed" {
			got[r.name] = r
		}
	}
	for i, fx := range leanOracleEscFixed {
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
			t.Errorf("fixed program %q: reads on %d lines, want %d\n%s", fx.name, len(lines), len(fx.reads), leanOracleEscShow(r.real))

			continue
		}
		for j, want := range fx.reads {
			saw := make(map[leanOracleEscWant]bool)
			for rd := range r.real {
				if rd.Line == lines[j] {
					saw[leanOracleEscWant{rd.Zero, rd.Src != 0, rd.SrcOut, rd.Quiet}] = true
				}
			}
			if !maps.Equal(saw, leanOracleEscSet(want)) {
				t.Errorf("fixed program %q, read %d: the runs saw %v, want %v", fx.name, j+1, saw, want)
			}
		}
	}
}

func leanOracleEscSet(ws []leanOracleEscWant) map[leanOracleEscWant]bool {
	out := make(map[leanOracleEscWant]bool)
	for _, w := range ws {
		out[w] = true
	}

	return out
}

// leanOracleEscMaxUndecided is how many functions the analyzer reports a store
// of where no run on the largest budget read the zero of it, in a program that
// passes Prog.wf: loops whose reported run is longer than the budget.
const leanOracleEscMaxUndecided = 0

func TestResultZeroEscapeMatchesRuns(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	leanEscSetup(t, dir)
	pkgs := leanEscPackages(leanEscRandomPackages, leanEscPerPackage)
	pkgs = append(pkgs, leanOracleEscFixedFuncs())
	funcs, paths := leanEscWriteSources(t, dir, pkgs)
	sink := &leanEscSink{packages: make(map[string]*leanEscPackage)}
	analysistest.Run(t, dir, leanEscProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	all, skipped := leanEscCollect(t, sink, funcs, paths)
	var cases []*leanEscCase
	notRun := make(map[string]int)
	for _, c := range all {
		c.goReported = make(map[[2]int]bool)
		for slot, pos := range c.stores {
			c.goReported[slot] = sink.packages[c.pkg].reported[pos]
		}
		switch {
		case c.f.star == "":
			notRun["a function with no text of its own for the oracle"]++
		case c.usesAny(leanOracleEscSkipKinds...):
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

	results := leanOracleEscRound(t, cases, leanOracleEscBudget)
	leanOracleEscCompare(t, results)
	leanOracleEscCheckFixed(t, results)
	if t.Failed() {
		return
	}
	pending := leanOracleEscAnalyzer(t, results)
	deepened := len(pending)
	for _, r := range results {
		r.deepened = slices.Contains(pending, r.leanEscCase)
	}
	budget := leanOracleEscBudget
	for _, budget = range leanOracleEscDeepBudgets {
		if len(pending) == 0 {
			break
		}
		deep := leanOracleEscRound(t, pending, budget)
		leanOracleEscCompare(t, deep)
		pending = leanOracleEscAnalyzer(t, deep)
	}
	for _, c := range pending {
		t.Logf("%s.%s: the analyzer reports a store and no run on %d choices reads its zero\n%s", c.pkg, c.name, budget, c.f.text)
	}
	if len(pending) > leanOracleEscMaxUndecided {
		t.Errorf("%d functions are undecided on %d choices, want at most %d", len(pending), budget, leanOracleEscMaxUndecided)
	}
	t.Logf("%d functions needed more than %d choices to read the zero the analyzer reports", deepened, leanOracleEscBudget)
	leanOracleEscFloors(t, results)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}
