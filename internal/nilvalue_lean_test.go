//go:build leanmodel

// The differential test of the nil value rule: it reads the real SSA of
// generated functions into the Lean model of proof/Molint/NilValue, asks the
// model whether it reports each return, and holds the answer to what the
// analyzer reports at that return. A function has one pointer result and no
// trailing error or bool, so return-nil judges the returned value alone, with
// the tracer that every rule that reads a nil value shares. The same test,
// in the dialect of mo.Result, holds result-zero to the same model
// (internal/resultzero_lean_test.go).
//
//declscope:namespace leanNilValue
package internal

import (
	"encoding/json"
	"fmt"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/nilcheck"
	"github.com/mpyw/molint/internal/rule"
)

const (
	// leanNilValuePackages packages of leanNilValuePerPackage functions each are
	// generated.
	leanNilValuePackages   = 120
	leanNilValuePerPackage = 100
	// leanNilValueMinCompared is how many programs the Lean model must have judged.
	// Observed: 28373.
	leanNilValueMinCompared = 7093
	// leanNilValueMaxSkippedPercent is the share of the programs the test may drop.
	// Observed: 0.
	leanNilValueMaxSkippedPercent = 10
)

// leanNilValueOperand is what a φ takes on one edge, as proof/Molint/NilValue/Json.lean
// reads it.
type leanNilValueOperand struct {
	Val   leanRef `json:"val"`
	Check string  `json:"check"`
}

type leanNilValuePhi struct {
	Blk int                   `json:"blk"`
	Ops []leanNilValueOperand `json:"ops"`
}

// leanNilValueProg is one return of a function, as the model reads it.
type leanNilValueProg struct {
	Preds    [][]int           `json:"preds"`
	Phis     []leanNilValuePhi `json:"phis"`
	Ret      int               `json:"ret"`
	RetV     leanRef           `json:"retV"`
	RetCheck string            `json:"retCheck"`
}

// leanNilValueReturn is one return of a generated function: its program, or why
// the program is outside the model.
type leanNilValueReturn struct {
	pos  token.Pos
	line int
	fn   string
	prog *leanNilValueProg
	skip string
}

type leanNilValuePackage struct {
	returns []leanNilValueReturn
	// reported holds the positions where the analyzer reports the rule of the
	// dialect.
	reported map[token.Pos]bool
}

type leanNilValueSink struct {
	mu       sync.Mutex
	packages map[string]*leanNilValuePackage
}

func (s *leanNilValueSink) add(path string, p *leanNilValuePackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanNilValueDialect is what the test reads of the rule it holds to the model:
// the type of the values the rule judges, the constants and calls it sees,
// and the rule whose reports it captures. The generator writes every
// function in the dialect of nil, and source puts it into the dialect of the
// rule.
type leanNilValueDialect struct {
	// rule is the rule whose reports at a return the analyzer is held to.
	rule rule.Name
	// prefix starts the name of each generated package, and fixed names the
	// package of the fixed programs.
	prefix, fixed string
	// header is a generated package up to its functions, with the package
	// name as its one placeholder.
	header string
	// source writes a function of the generator, in the dialect of nil, in
	// this one.
	source func(string) string
	// is reports whether a value of type t is one the rule judges.
	is func(t types.Type) bool
	// leaf reads a value that is no φ: "bad", "built" or "out", or "" when it
	// is outside the model.
	leaf func(v ssa.Value) string
	// setup writes what a generated package imports into the GOPATH.
	setup func(t *testing.T, dir string)
}

// leanNilValueNil is the dialect of the nil value rule: a pointer, and nil.
var leanNilValueNil = &leanNilValueDialect{
	rule:   rule.ReturnNil,
	prefix: "nil",
	fixed:  "nilfixed",
	header: leanHeader,
	source: func(text string) string { return text },
	is:     leanIsPointer,
	leaf: func(v ssa.Value) string {
		switch v := v.(type) {
		case *ssa.Const:
			if v.IsNil() {
				return "bad"
			}
		case *ssa.Alloc:
			return "built"
		case *ssa.Call, *ssa.Parameter:
			return "out"
		}

		return ""
	},
	setup: func(*testing.T, string) {},
}

// probe is an analyzer that runs molint on its own pass, with the reports
// captured, and reads each generated function from the same SSA.
func (d *leanNilValueDialect) probe(sink *leanNilValueSink) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "lean" + d.prefix + "probe",
		Doc:      "reads generated functions into the Lean nil value model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanNilValuePackage{reported: make(map[token.Pos]bool)}
			molint := *pass
			molint.Report = func(diag analysis.Diagnostic) {
				if strings.HasSuffix(diag.Message, " ["+string(d.rule)+"]") {
					pkg.reported[diag.Pos] = true
				}
			}
			if _, err := Run(&molint, Config{On: rule.OnByDefault}); err != nil {
				return nil, err
			}
			for _, fn := range info.SrcFuncs {
				if d.generated(fn) {
					for _, r := range d.readFunc(fn) {
						r.line = pass.Fset.Position(r.pos).Line
						pkg.returns = append(pkg.returns, r)
					}
				}
			}
			sink.add(pass.Pkg.Path(), pkg)

			return nil, nil
		},
	}
}

// generated reports whether fn has the shape of a generated function: one
// result, of the type the rule judges.
func (d *leanNilValueDialect) generated(fn *ssa.Function) bool {
	res := fn.Signature.Results()

	return fn.Parent() == nil && res.Len() == 1 && d.is(res.At(0).Type())
}

// readFunc reads the SSA of fn into one program per return.
func (d *leanNilValueDialect) readFunc(fn *ssa.Function) []leanNilValueReturn {
	base, ids, skip := d.scan(fn)
	var out []leanNilValueReturn
	for _, b := range fn.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		r := leanNilValueReturn{pos: ret.Pos(), fn: fn.Name(), skip: skip}
		if skip == "" {
			prog := *base
			prog.Ret = b.Index
			prog.RetCheck = leanNilValueCheck(nilcheck.At(ret.Results[0], b))
			prog.RetV, r.skip = d.ref(ret.Results[0], ids)
			if r.skip == "" {
				r.prog = &prog
			}
		}
		out = append(out, r)
	}

	return out
}

// scan reads what the returns of fn share: the blocks' predecessors and
// every φ of the type, with what each takes along each edge. The reason is
// not empty when the function is outside the model.
func (d *leanNilValueDialect) scan(fn *ssa.Function) (*leanNilValueProg, map[*ssa.Phi]int, string) {
	for i, b := range fn.Blocks {
		if b.Index != i {
			panic(fmt.Sprintf("%s: block %d is at index %d", fn.Name(), b.Index, i))
		}
	}
	ids := make(map[*ssa.Phi]int)
	var phis []*ssa.Phi
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			phi, ok := in.(*ssa.Phi)
			if !ok {
				break
			}
			if d.is(phi.Type()) {
				ids[phi] = len(phis)
				phis = append(phis, phi)
			}
		}
	}
	prog := &leanNilValueProg{Preds: make([][]int, len(fn.Blocks)), Phis: make([]leanNilValuePhi, 0, len(phis))}
	for i, b := range fn.Blocks {
		prog.Preds[i] = make([]int, len(b.Preds))
		for k, pred := range b.Preds {
			prog.Preds[i][k] = pred.Index
		}
	}
	for _, phi := range phis {
		b := phi.Block()
		ops := make([]leanNilValueOperand, len(phi.Edges))
		for k, v := range phi.Edges {
			ref, skip := d.ref(v, ids)
			if skip != "" {
				return nil, nil, skip
			}
			ops[k] = leanNilValueOperand{Val: ref, Check: leanNilValueCheck(nilcheck.OnEdge(v, b.Preds[k], b))}
		}
		prog.Phis = append(prog.Phis, leanNilValuePhi{Blk: b.Index, Ops: ops})
	}

	return prog, ids, ""
}

// leanNilValueCheck is what the checks against nil say, as the model's check.
func leanNilValueCheck(st nilcheck.State) string {
	switch st {
	case nilcheck.Nil:
		return "isBad"
	case nilcheck.NonNil:
		return "notBad"
	}

	return "none"
}

// ref is v as a value of the model.
func (d *leanNilValueDialect) ref(v ssa.Value, ids map[*ssa.Phi]int) (leanRef, string) {
	if phi, ok := v.(*ssa.Phi); ok {
		if id, ok := ids[phi]; ok {
			return leanRef{name: "phi", phi: id}, ""
		}
	} else if name := d.leaf(v); name != "" {
		return leanRef{name: name}, ""
	}

	return leanRef{}, fmt.Sprintf("a value of kind %T", v)
}

// leanNilValueCase is a program that was compared.
type leanNilValueCase struct {
	pkg string
	leanNilValueReturn
	// wf and reports are what the Lean model answers, and analyzer what the
	// analyzer does at the return.
	wf, reports, analyzer bool
}

type leanNilValueAnswer struct {
	Wf      bool `json:"wf"`
	Reports bool `json:"reports"`
}

func TestNilValueAgreesWithLean(t *testing.T) { leanNilValueAgrees(t, leanNilValueNil) }

func leanNilValueAgrees(t *testing.T, d *leanNilValueDialect) {
	start := time.Now()
	dir := t.TempDir()
	d.setup(t, dir)
	sources, paths := d.writeSources(t, dir)
	sink := &leanNilValueSink{packages: make(map[string]*leanNilValuePackage)}
	analysistest.Run(t, dir, d.probe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, skipped := leanNilValueCollect(t, sink, sources, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "nilvalue", "prog": c.prog}
	}
	mismatches := 0
	askStart := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %s for %d programs", time.Since(askStart).Round(time.Millisecond), len(requests))
	for i, raw := range answers {
		var a leanNilValueAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c := cases[i]
		c.wf, c.reports = a.Wf, a.Reports
		c.analyzer = sink.packages[c.pkg].reported[c.pos]
		if c.analyzer != c.reports {
			mismatches++
			if mismatches <= 5 {
				prog, _ := json.Marshal(c.prog)
				t.Errorf("%s.%s, line %d: the analyzer reports %s %v, the Lean model %v (wf %v)\n%s\n%s",
					c.pkg, c.fn, c.line, d.rule, c.analyzer, c.reports, c.wf, sources[c.pkg+"."+c.fn], prog)
			}
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d programs differ", mismatches, len(cases))
	}
	leanNilValueHoldWF(t, cases, sources)
	d.fixedCases(t, cases)
	leanNilValueFloors(t, cases, skipped)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// writeSources writes the generated packages under dir, a GOPATH, and
// returns the source of each function by "package.function", and the import
// paths. The last package holds the fixed programs.
func (d *leanNilValueDialect) writeSources(t *testing.T, dir string) (map[string]string, []string) {
	t.Helper()
	sources := make(map[string]string)
	var paths []string
	write := func(name string, funcs []leanFunc) {
		var sb strings.Builder
		fmt.Fprintf(&sb, d.header, name)
		for _, f := range funcs {
			text := d.source(f.text)
			sb.WriteString(text)
			sb.WriteByte('\n')
			sources[name+"."+f.name] = text
		}
		pkgDir := filepath.Join(dir, "src", name)
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, name+".go"), []byte(sb.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		paths = append(paths, name)
	}
	for i := range leanNilValuePackages {
		write(fmt.Sprintf("%s%02d", d.prefix, i), leanNilValueGenerate(leanNilValueSeedBase(t)+uint64(i+1), leanNilValuePerPackage))
	}
	write(d.fixed, leanNilValueFixed)

	return sources, paths
}

// leanNilValueSeedBase is where the seeds of the generated packages start. The
// packages of seeds 1 to leanNilValuePackages are the same on every run, so that
// the floors hold and a failure repeats. MOLINT_LEAN_SEED moves the start, to
// look at more programs than that.
func leanNilValueSeedBase(t *testing.T) uint64 {
	t.Helper()
	v := os.Getenv("MOLINT_LEAN_SEED")
	if v == "" {
		return 0
	}
	n, err := strconv.ParseUint(v, 10, 64)
	if err != nil {
		t.Fatalf("MOLINT_LEAN_SEED is %q, not a number", v)
	}

	return n
}

// leanNilValueCollect lists the programs the model can read, in a fixed order,
// and counts the others by reason. It fails the test when a generated
// function went missing.
func leanNilValueCollect(t *testing.T, sink *leanNilValueSink, sources map[string]string, paths []string) ([]*leanNilValueCase, map[string]int) {
	t.Helper()
	var cases []*leanNilValueCase
	skipped := make(map[string]int)
	seen := make(map[string]bool)
	for _, path := range paths {
		pkg := sink.packages[path]
		if pkg == nil {
			t.Fatalf("the probe did not run on %s", path)
		}
		for _, r := range pkg.returns {
			seen[path+"."+r.fn] = true
			if r.prog == nil {
				skipped[r.skip]++
				continue
			}
			cases = append(cases, &leanNilValueCase{pkg: path, leanNilValueReturn: r})
		}
	}
	for name := range sources {
		if !seen[name] {
			t.Fatalf("the probe read no return of %s", name)
		}
	}

	return cases, skipped
}

// leanNilValueHoldWF holds Prog.wf to a second reading of the real SSA: the model
// calls a program well formed exactly when no check of it is dead, a
// `v == nil` on a value that no run makes nil. Every other clause of Prog.wf is a
// fact about SSA, and a program that fails one has no reason, so it fails
// the test.
func leanNilValueHoldWF(t *testing.T, cases []*leanNilValueCase, sources map[string]string) {
	t.Helper()
	notWF, wrong := 0, 0
	for _, c := range cases {
		if !c.wf {
			notWF++
		}
		if c.wf == c.prog.deadCheck() {
			wrong++
			if wrong <= 5 {
				prog, _ := json.Marshal(c.prog)
				t.Errorf("%s.%s, line %d: Prog.wf is %v, and the program has a dead check: %v\n%s\n%s",
					c.pkg, c.fn, c.line, c.wf, c.prog.deadCheck(), sources[c.pkg+"."+c.fn], prog)
			}
		}
	}
	if wrong > 0 {
		t.Errorf("%d of %d programs have a Prog.wf that is not the absence of a dead check", wrong, len(cases))
	}
	t.Logf("not well formed: %d, all of them with a dead check", notWF)
}

// nilable returns for each φ whether some run may give it as nil, or as a
// value from outside that a check makes nil: it takes, on an edge not
// checked non-nil, the constant, a value from outside, or a φ that does.
func (p *leanNilValueProg) nilable() []bool {
	nilable := make([]bool, len(p.Phis))
	for changed := true; changed; {
		changed = false
		for id, ph := range p.Phis {
			if nilable[id] {
				continue
			}
			for _, op := range ph.Ops {
				if op.Check != "notBad" && leanNilValueMayBeNil(op.Val, nilable) {
					nilable[id], changed = true, true

					break
				}
			}
		}
	}

	return nilable
}

// leanNilValueMayBeNil reports whether some run may give r as nil, where nilable
// says it of each φ.
func leanNilValueMayBeNil(r leanRef, nilable []bool) bool {
	switch {
	case r.isPhi():
		return nilable[r.phi]
	case r.name == "built":
		return false
	}

	return true
}

// deadCheck reports whether a value that no run makes nil is checked nil,
// on a φ edge or at the use. Such a run cannot pass the check.
func (p *leanNilValueProg) deadCheck() bool {
	nilable := p.nilable()
	if p.RetCheck == "isBad" && !leanNilValueMayBeNil(p.RetV, nilable) {
		return true
	}
	for _, ph := range p.Phis {
		for _, op := range ph.Ops {
			if op.Check == "isBad" && !leanNilValueMayBeNil(op.Val, nilable) {
				return true
			}
		}
	}

	return false
}

// fixedCases holds the fixed programs to what each must do. The model
// and the analyzer have agreed on them already, so this holds the programs to
// the shapes they stand for. A program has one verdict per return.
func (d *leanNilValueDialect) fixedCases(t *testing.T, cases []*leanNilValueCase) {
	t.Helper()
	type verdict struct{ reports, wf bool }
	want := map[string][]verdict{
		// a, b = b, nil: the nil reaches a in two rounds.
		"Swap": {{true, true}},
		// a, b = b, a: no nil.
		"Cycle": {{false, true}},
		// the returns are in block order: the one after the loop, then y, then
		// x. The nil edge of the loop φ comes after the edge through x, and
		// the return of x, after that of y, must see that y is nil.
		"Memo3": {{false, true}, {true, true}, {true, true}},
		// the edge that keeps q is checked non-nil.
		"CheckStops": {{false, true}},
		// the check on a's loop edge stops the nil that b brings.
		"LoopCheck": {{false, true}},
		// q := &T{}; if q == nil { return q }: the dead check is reported, and
		// the model calls that program not well formed. The other return has no
		// check.
		"Dead": {{true, false}, {false, true}},
	}
	got := make(map[string][]verdict)
	for _, c := range cases {
		if c.pkg == d.fixed {
			got[c.fn] = append(got[c.fn], verdict{c.reports, c.wf})
		}
	}
	for fn, verdicts := range want {
		if !slices.Equal(got[fn], verdicts) {
			t.Errorf("%s: (reports, well formed) at its returns is %v, want %v", fn, got[fn], verdicts)
		}
	}
}

// leanNilValueFloors fails the test when a shape that must be generated was not,
// and logs how many there were of each.
func leanNilValueFloors(t *testing.T, cases []*leanNilValueCase, skipped map[string]int) {
	t.Helper()
	counts := make(map[string]int)
	perFunc := make(map[string]int)
	for _, c := range cases {
		perFunc[c.pkg+"."+c.fn]++
		for _, s := range leanNilValueShapes {
			if s.has(c) {
				counts[s.name]++
			}
		}
	}
	several, differ := 0, 0
	verdicts := make(map[string][]bool)
	for _, n := range perFunc {
		if n > 1 {
			several++
		}
	}
	for _, c := range cases {
		name := c.pkg + "." + c.fn
		verdicts[name] = append(verdicts[name], c.reports)
	}
	for _, vs := range verdicts {
		if slices.Contains(vs, true) && slices.Contains(vs, false) {
			differ++
		}
	}
	skippedTotal := 0
	for _, reason := range slices.Sorted(maps.Keys(skipped)) {
		skippedTotal += skipped[reason]
		t.Logf("skipped %5d: %s", skipped[reason], reason)
	}
	total := len(cases) + skippedTotal
	t.Logf("compared %d of %d programs, skipped %d", len(cases), total, skippedTotal)
	if len(cases) < leanNilValueMinCompared {
		t.Errorf("compared %d programs, want at least %d", len(cases), leanNilValueMinCompared)
	}
	if skippedTotal*100 > total*leanNilValueMaxSkippedPercent {
		t.Errorf("skipped %d of %d programs, want at most %d%%", skippedTotal, total, leanNilValueMaxSkippedPercent)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-72s %5d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d programs, want at least %d", name, n, min)
		}
	}
	for _, s := range leanNilValueShapes {
		floor(s.name, counts[s.name], s.min)
	}
	floor("function with several returns", several, leanNilValueMinSeveralReturns)
	floor("function with a reported return and a silent one", differ, leanNilValueMinReturnsDiffer)
}

// leanNilValueMinSeveralReturns is how many functions must have more than one
// return compared. Observed: 7437.
const leanNilValueMinSeveralReturns = 1859

// leanNilValueMinReturnsDiffer is how many functions must have a return that is
// reported and one that is not, which the tracer judges with what it
// remembered of the one before. Observed: 5104.
const leanNilValueMinReturnsDiffer = 1276

// leanNilValueShape is a kind of program the test must have compared, and how
// many times at least.
type leanNilValueShape struct {
	name string
	min  int
	has  func(c *leanNilValueCase) bool
}

var leanNilValueShapes = []leanNilValueShape{
	// observed 13614
	{"reported", 3403, func(c *leanNilValueCase) bool { return c.reports }},
	// observed 14759
	{"silent", 3689, func(c *leanNilValueCase) bool { return !c.reports }},
	// observed 1333
	{"reported, the nil is two φs away or more", 333, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.nilDistance() >= 2
	}},
	// observed 859
	{"reported, a cycle of φs is on the way", 214, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.phiCycle()
	}},
	// observed 10355
	{"a block has several φs", 2588, func(c *leanNilValueCase) bool { return c.prog.severalPhis() }},
	// observed 4790
	{"reported, the use is checked nil", 1197, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.RetCheck == "isBad"
	}},
	// observed 4783
	{"silent, the use is checked non-nil", 1195, func(c *leanNilValueCase) bool {
		return !c.reports && c.prog.RetCheck == "notBad"
	}},
	// observed 7663
	{"reported, an edge is checked nil", 1915, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.anyEdge(func(op leanNilValueOperand) bool { return op.Check == "isBad" })
	}},
	// observed 4088
	{"reported, a value from outside is checked nil on its edge", 1022, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.anyEdge(func(op leanNilValueOperand) bool { return op.Val.name == "out" && op.Check == "isBad" })
	}},
	// observed 3188
	{"silent, an edge is checked non-nil, and a nil is on the way to it", 797, func(c *leanNilValueCase) bool {
		return !c.reports && c.prog.checkedNilEdge()
	}},
	// observed 629
	{"silent, a nil is on some path and no check stops it", 157, func(c *leanNilValueCase) bool {
		return !c.reports && c.prog.RetCheck == "none" && c.prog.nilConstant() && !c.prog.anyEdge(func(op leanNilValueOperand) bool { return op.Check != "none" })
	}},
	// observed 470
	{"silent, a cycle of φs is on the way", 117, func(c *leanNilValueCase) bool {
		return !c.reports && c.prog.phiCycle()
	}},
	// observed 2269
	{"reported, a φ takes a φ of its own block", 567, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.sameBlockPhi()
	}},
	// observed 4401
	{"reported, an edge checked nil takes a φ", 1100, func(c *leanNilValueCase) bool {
		return c.reports && c.prog.anyEdge(func(op leanNilValueOperand) bool { return op.Check == "isBad" && op.Val.isPhi() })
	}},
	// observed 2583
	{"reported, not well formed", 645, func(c *leanNilValueCase) bool { return c.reports && !c.wf }},
}

// sameBlockPhi reports whether a φ takes a φ that sits in its own block, as
// a loop header's does when `a, b = b, nil` swaps its variables.
func (p *leanNilValueProg) sameBlockPhi() bool {
	for _, ph := range p.Phis {
		for _, op := range ph.Ops {
			if op.Val.isPhi() && p.Phis[op.Val.phi].Blk == ph.Blk {
				return true
			}
		}
	}

	return false
}

// anyEdge reports whether a φ operand satisfies ok.
func (p *leanNilValueProg) anyEdge(ok func(leanNilValueOperand) bool) bool {
	for _, ph := range p.Phis {
		if slices.ContainsFunc(ph.Ops, ok) {
			return true
		}
	}

	return false
}

// severalPhis reports whether a block has more than one φ.
func (p *leanNilValueProg) severalPhis() bool {
	perBlock := make(map[int]int)
	for _, ph := range p.Phis {
		perBlock[ph.Blk]++
		if perBlock[ph.Blk] > 1 {
			return true
		}
	}

	return false
}

// nilConstant reports whether some φ takes the constant.
func (p *leanNilValueProg) nilConstant() bool {
	return p.anyEdge(func(op leanNilValueOperand) bool { return op.Val.name == "bad" })
}

// phiCycle reports whether the φ that is returned is, through its operands,
// a φ that it reaches again.
func (p *leanNilValueProg) phiCycle() bool {
	if !p.RetV.isPhi() {
		return false
	}
	seen := make(map[int]bool)
	var reaches func(id int) bool
	reaches = func(id int) bool {
		for _, op := range p.Phis[id].Ops {
			if !op.Val.isPhi() {
				continue
			}
			if op.Val.phi == p.RetV.phi || !seen[op.Val.phi] && func() bool {
				seen[op.Val.phi] = true

				return reaches(op.Val.phi)
			}() {
				return true
			}
		}

		return false
	}

	return reaches(p.RetV.phi)
}

// nilDistance is how many φs the returned value is from a nil that no check
// has to stop: 0 when it is the constant or checked nil, and -1 when no
// chain of unchecked edges brings one.
func (p *leanNilValueProg) nilDistance() int {
	const far = 1 << 30
	dist := make([]int, len(p.Phis))
	for i := range dist {
		dist[i] = far
	}
	opDist := func(op leanNilValueOperand) int {
		switch {
		case op.Check == "isBad" || op.Check == "none" && op.Val.name == "bad":
			return 0
		case op.Check != "none":
			return far
		case op.Val.isPhi():
			return dist[op.Val.phi]
		}

		return far
	}
	for range len(p.Phis) {
		for id, ph := range p.Phis {
			for _, op := range ph.Ops {
				if d := opDist(op); d < far && d+1 < dist[id] {
					dist[id] = d + 1
				}
			}
		}
	}
	d := opDist(leanNilValueOperand{Val: p.RetV, Check: p.RetCheck})
	if d >= far {
		return -1
	}

	return d
}

// checkedNilEdge reports whether an edge is checked non-nil that takes a φ
// that may be nil, and the returned value is not checked itself.
func (p *leanNilValueProg) checkedNilEdge() bool {
	nilable := p.nilable()

	return p.anyEdge(func(op leanNilValueOperand) bool {
		return op.Check == "notBad" && op.Val.isPhi() && nilable[op.Val.phi]
	})
}
