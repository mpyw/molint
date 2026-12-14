//go:build leanmodel

// The differential test of the return-nil pairing rule: it reads the real SSA
// of generated functions into the Lean model of proof/Molint/Pairing, asks
// the model whether it reports each return, and holds the answer to what the
// analyzer reports at that return.
//
//declscope:namespace lean
package internal

import (
	"encoding/json"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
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
	// leanPackages packages of leanPerPackage functions each are generated.
	leanPackages   = 150
	leanPerPackage = 100
	// leanMinCompared is how many programs the Lean model must have judged.
	// Observed: 21536.
	leanMinCompared = 5000
	// leanMaxSkippedPercent is the share of the programs the test may drop.
	// Observed: 33.
	leanMaxSkippedPercent = 40
)

// leanRef is a value of the model: a constant or an outside value by its
// name, or the φ of a block.
type leanRef struct {
	name string
	phi  int
}

func (r leanRef) MarshalJSON() ([]byte, error) {
	if r.isPhi() {
		return json.Marshal(map[string]int{"phi": r.phi})
	}

	return json.Marshal(r.name)
}

func (r leanRef) isPhi() bool { return r.name == "phi" }

// leanEdge is an incoming edge of a block, as proof/Main.lean reads it.
type leanEdge struct {
	Pred   int     `json:"pred"`
	Uop    leanRef `json:"uop"`
	Ucheck string  `json:"ucheck"`
	Sop    leanRef `json:"sop"`
}

type leanBlock struct {
	U     bool       `json:"u"`
	S     bool       `json:"s"`
	Edges []leanEdge `json:"edges"`
	// header is set on a loop header. The model does not read it.
	header bool
}

// leanProg is one return of a function, as the model reads it.
type leanProg struct {
	Blocks   []leanBlock `json:"blocks"`
	Ret      int         `json:"ret"`
	RetP     leanRef     `json:"retP"`
	RetCheck string      `json:"retCheck"`
	RetS     leanRef     `json:"retS"`
}

// leanReturn is one return of a generated function: its program, or why the
// program is outside the model.
type leanReturn struct {
	pos   token.Pos
	line  int
	fn    string
	boolS bool
	prog  *leanProg
	skip  string
}

// leanPackage is what the probe found in one package.
type leanPackage struct {
	returns []leanReturn
	// reported holds the positions where the analyzer reports return-nil.
	reported map[token.Pos]bool
}

type leanSink struct {
	mu       sync.Mutex
	packages map[string]*leanPackage
}

func (s *leanSink) add(path string, p *leanPackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanProbe is an analyzer that runs molint on its own pass, with the
// reports captured, and reads each generated function from the same SSA.
func leanProbe(sink *leanSink) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanprobe",
		Doc:      "reads generated functions into the Lean model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanPackage{reported: make(map[token.Pos]bool)}
			molint := *pass
			molint.Report = func(d analysis.Diagnostic) {
				if strings.HasSuffix(d.Message, " ["+string(rule.ReturnNil)+"]") {
					pkg.reported[d.Pos] = true
				}
			}
			if _, err := Run(&molint, Config{On: rule.OnByDefault}); err != nil {
				return nil, err
			}
			for _, fn := range info.SrcFuncs {
				if leanGenerated(fn) {
					for _, r := range leanReadFunc(fn) {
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

// leanGenerated reports whether fn has the shape of a generated function:
// two results, a pointer and an error or a bool.
func leanGenerated(fn *ssa.Function) bool {
	res := fn.Signature.Results()
	if fn.Parent() != nil || res.Len() != 2 || !leanIsPointer(res.At(0).Type()) {
		return false
	}

	return leanIsError(res.At(1).Type()) || leanIsBool(res.At(1).Type())
}

func leanIsPointer(t types.Type) bool {
	_, ok := t.Underlying().(*types.Pointer)

	return ok
}

func leanIsError(t types.Type) bool { return types.Identical(t, types.Universe.Lookup("error").Type()) }

func leanIsBool(t types.Type) bool { return types.Identical(t, types.Typ[types.Bool]) }

func leanCheck(st nilcheck.State) string {
	switch st {
	case nilcheck.Nil:
		return "isNil"
	case nilcheck.NonNil:
		return "notNil"
	}

	return "none"
}

// leanFn is what the reader knows of one function before it reads a return.
type leanFn struct {
	fn *ssa.Function
	// boolS is true when the second result is a bool, false for an error.
	boolS bool
	// phiU and phiS are the φ of u and of s in each block, by block index.
	phiU, phiS []*ssa.Phi
	// values holds every value the function has: parameters, instructions,
	// and the operands of the instructions.
	values []ssa.Value
	blocks []leanBlock
	// slots holds the check each value has where a φ of u takes it as an
	// operand. A value that is not a φ has the same in all of its slots.
	slots map[ssa.Value]string
}

// leanReadFunc reads the SSA of fn into one program per return.
func leanReadFunc(fn *ssa.Function) []leanReturn {
	lf, skip := leanScan(fn)
	var out []leanReturn
	for _, b := range fn.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		r := leanReturn{pos: ret.Pos(), fn: fn.Name(), boolS: leanIsBool(fn.Signature.Results().At(1).Type()), skip: skip}
		if skip == "" {
			r.prog, r.skip = lf.prog(ret)
		}
		out = append(out, r)
	}

	return out
}

// leanScan reads what the returns of fn share: the φs, and the edges. The
// reason is not empty when the function is outside the model.
func leanScan(fn *ssa.Function) (*leanFn, string) {
	lf := &leanFn{
		fn:    fn,
		boolS: leanIsBool(fn.Signature.Results().At(1).Type()),
		phiU:  make([]*ssa.Phi, len(fn.Blocks)),
		phiS:  make([]*ssa.Phi, len(fn.Blocks)),
		slots: make(map[ssa.Value]string),
	}
	for i, b := range fn.Blocks {
		if b.Index != i {
			panic(fmt.Sprintf("%s: block %d is at index %d", fn.Name(), b.Index, i))
		}
	}
	lf.values = leanValues(fn)
	if skip := lf.findPhis(); skip != "" {
		return nil, skip
	}
	if skip := lf.readBlocks(); skip != "" {
		return nil, skip
	}
	if skip := lf.holdEdges(); skip != "" {
		return nil, skip
	}

	return lf, ""
}

// leanValues lists the values of fn once each: the parameters, and the value
// and the operands of each instruction.
func leanValues(fn *ssa.Function) []ssa.Value {
	seen := make(map[ssa.Value]bool)
	var out []ssa.Value
	add := func(v ssa.Value) {
		if v != nil && !seen[v] {
			seen[v] = true
			out = append(out, v)
		}
	}
	for _, p := range fn.Params {
		add(p)
	}
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if v, ok := in.(ssa.Value); ok {
				add(v)
			}
			for _, op := range in.Operands(nil) {
				add(*op)
			}
		}
	}

	return out
}

// findPhis sets the φ of u and the φ of s of each block. A function with
// two of one kind in a block, or a φ of any other type, is outside the model.
func (lf *leanFn) findPhis() string {
	res := lf.fn.Signature.Results()
	for i, b := range lf.fn.Blocks {
		for _, in := range b.Instrs {
			phi, ok := in.(*ssa.Phi)
			if !ok {
				break
			}
			slot := &lf.phiU[i]
			switch {
			case types.Identical(phi.Type(), res.At(0).Type()):
			case types.Identical(phi.Type(), res.At(1).Type()):
				slot = &lf.phiS[i]
			default:
				return "a φ of another type"
			}
			if *slot != nil {
				return "two φs in a block"
			}
			*slot = phi
		}
	}

	return ""
}

// readBlocks makes the blocks of the model: each edge, with what the φs of u
// and of s bring along it.
func (lf *leanFn) readBlocks() string {
	for i, b := range lf.fn.Blocks {
		blk := leanBlock{U: lf.phiU[i] != nil, S: lf.phiS[i] != nil, Edges: make([]leanEdge, 0, len(b.Preds))}
		for _, pred := range b.Preds {
			blk.header = blk.header || b.Dominates(pred)
		}
		for k, pred := range b.Preds {
			e := leanEdge{Pred: pred.Index, Uop: leanRef{name: "nil"}, Ucheck: "none", Sop: leanRef{name: "bad"}}
			if blk.U {
				v := lf.phiU[i].Edges[k]
				ref, skip := leanPointer(v)
				if skip != "" {
					return skip
				}
				e.Uop, e.Ucheck = ref, leanCheck(nilcheck.OnEdge(v, pred, b))
			}
			if blk.S {
				ref, skip := lf.second(lf.phiS[i].Edges[k])
				if skip != "" {
					return skip
				}
				e.Sop = ref
			}
			blk.Edges = append(blk.Edges, e)
		}
		lf.blocks = append(lf.blocks, blk)
	}

	return ""
}

// holdEdges holds the function to what the model says. The model has a nil
// check on the edge slot of a φ operand, and one at the return. The analyzer
// reads the checks on an edge into a block that has a φ, for each value it
// carries along. A check on such an edge that is not on a φ operand of u is
// outside the model. An edge into a block with no φ is never read.
func (lf *leanFn) holdEdges() string {
	for _, v := range lf.values {
		for _, b := range lf.fn.Blocks {
			if lf.phiU[b.Index] == nil && lf.phiS[b.Index] == nil {
				continue
			}
			for k, pred := range b.Preds {
				if nilcheck.OnEdge(v, pred, b) == nilcheck.Unknown {
					continue
				}
				if lf.checkedError(v) {
					return "an error is checked"
				}
				if leanIsPointer(v.Type()) && (lf.phiU[b.Index] == nil || lf.phiU[b.Index].Edges[k] != v) {
					return "a pointer is checked outside a φ operand"
				}
			}
		}
	}
	for i := range lf.fn.Blocks {
		if lf.phiU[i] != nil {
			for k, v := range lf.phiU[i].Edges {
				if skip := lf.hold(v, lf.blocks[i].Edges[k].Ucheck); skip != "" {
					return skip
				}
			}
		}
	}

	return ""
}

// checkedError reports whether v is an error that the analyzer reads checks of.
func (lf *leanFn) checkedError(v ssa.Value) bool { return !lf.boolS && leanIsError(v.Type()) }

// hold records the check v has in one more slot. A value that is not a φ has
// one check, wherever the analyzer meets it.
func (lf *leanFn) hold(v ssa.Value, check string) string {
	if _, isPhi := v.(*ssa.Phi); isPhi {
		return ""
	}
	if was, ok := lf.slots[v]; ok && was != check {
		return "a value is checked differently in two slots"
	}
	lf.slots[v] = check

	return ""
}

// prog reads one return, on top of what the function gives.
func (lf *leanFn) prog(ret *ssa.Return) (*leanProg, string) {
	b := ret.Block()
	retP, skip := leanPointer(ret.Results[0])
	if skip != "" {
		return nil, skip
	}
	retS, skip := lf.second(ret.Results[1])
	if skip != "" {
		return nil, skip
	}
	for _, v := range lf.values {
		if nilcheck.At(v, b) == nilcheck.Unknown {
			continue
		}
		if lf.checkedError(v) {
			return nil, "an error is checked"
		}
		if leanIsPointer(v.Type()) && v != ret.Results[0] {
			return nil, "a pointer is checked at the return that is not the one returned"
		}
	}
	check := leanCheck(nilcheck.At(ret.Results[0], b))
	if was, ok := lf.slots[ret.Results[0]]; ok && was != check {
		return nil, "a value is checked differently in two slots"
	}

	return &leanProg{Blocks: lf.blocks, Ret: b.Index, RetP: retP, RetCheck: check, RetS: retS}, ""
}

// leanPointer is v as a value of u.
func leanPointer(v ssa.Value) (leanRef, string) {
	switch v := v.(type) {
	case *ssa.Const:
		if v.IsNil() {
			return leanRef{name: "nil"}, ""
		}
	case *ssa.Alloc:
		return leanRef{name: "lit"}, ""
	case *ssa.Phi:
		return leanRef{name: "phi", phi: v.Block().Index}, ""
	case *ssa.Call, *ssa.Parameter:
		return leanRef{name: "out"}, ""
	}

	return leanRef{}, fmt.Sprintf("a pointer value of kind %T", v)
}

// second is v as a value of s.
func (lf *leanFn) second(v ssa.Value) (leanRef, string) {
	switch v := v.(type) {
	case *ssa.Const:
		switch {
		case lf.boolS && v.Value != nil && v.Value.Kind() == constant.Bool && constant.BoolVal(v.Value):
			return leanRef{name: "bad"}, ""
		case lf.boolS && v.Value != nil && v.Value.Kind() == constant.Bool:
			return leanRef{name: "good"}, ""
		case !lf.boolS && v.IsNil():
			return leanRef{name: "bad"}, ""
		}
	case *ssa.MakeInterface:
		if !lf.boolS {
			return leanRef{name: "good"}, ""
		}
	case *ssa.Phi:
		return leanRef{name: "phi", phi: v.Block().Index}, ""
	case *ssa.Call, *ssa.Parameter:
		return leanRef{name: "out"}, ""
	}

	return leanRef{}, fmt.Sprintf("a second value of kind %T", v)
}

// leanCase is a program that was compared.
type leanCase struct {
	pkg string
	leanReturn
	// wf and reports are what the Lean model answers, and analyzer what the
	// analyzer does at the return.
	wf, reports, analyzer bool
}

type leanAnswer struct {
	Wf      bool `json:"wf"`
	Reports bool `json:"reports"`
}

func TestPairingAgreesWithLean(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanWriteSources(t, dir)
	sink := &leanSink{packages: make(map[string]*leanPackage)}
	analysistest.Run(t, dir, leanProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, skipped := leanCollect(t, sink, sources, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "pairing", "prog": c.prog}
	}
	mismatches := 0
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanAnswer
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
				t.Errorf("%s.%s, line %d: the analyzer reports return-nil %v, the Lean model %v (wf %v)\n%s\n%s",
					c.pkg, c.fn, c.line, c.analyzer, c.reports, c.wf, sources[c.pkg+"."+c.fn], prog)
			}
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d programs differ", mismatches, len(cases))
	}
	leanFixed(t, cases)
	leanExplainNotWF(t, cases, sources)
	leanFloors(t, cases, skipped)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// leanWriteSources writes the generated packages under dir, a GOPATH, and
// returns the source of each function by "package.function", and the import
// paths. The last package holds the fixed case.
func leanWriteSources(t *testing.T, dir string) (map[string]string, []string) {
	t.Helper()
	sources := make(map[string]string)
	var paths []string
	write := func(name, body string, funcs []leanFunc) {
		var sb strings.Builder
		fmt.Fprintf(&sb, leanHeader, name)
		sb.WriteString(body)
		for _, f := range funcs {
			sb.WriteString(f.text)
			sb.WriteByte('\n')
			sources[name+"."+f.name] = f.text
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
	for i := range leanPackages {
		write(fmt.Sprintf("gen%02d", i), "", leanGenerate(uint64(i+1), leanPerPackage))
	}
	write("fixed", "", []leanFunc{{name: "Mismatched", text: leanFixedSource}})

	return sources, paths
}

// leanCollect lists the programs the model can read, in a fixed order, and
// counts the others by reason. It fails the test when a generated function
// went missing.
func leanCollect(t *testing.T, sink *leanSink, sources map[string]string, paths []string) ([]*leanCase, map[string]int) {
	t.Helper()
	var cases []*leanCase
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
			cases = append(cases, &leanCase{pkg: path, leanReturn: r})
		}
	}
	for name := range sources {
		if !seen[name] {
			t.Fatalf("the probe read no return of %s", name)
		}
	}

	return cases, skipped
}

// leanFixed holds the former false positive of issue #65: u and err are φs of
// two blocks, so the program is not coherent. The rule takes the later block
// first, and reports it no more.
func leanFixed(t *testing.T, cases []*leanCase) {
	t.Helper()
	found := 0
	for _, c := range cases {
		if c.pkg != "fixed" {
			continue
		}
		found++
		prog, _ := json.Marshal(c.prog)
		t.Logf("Mismatched, as the model reads it: %s", prog)
		if c.wf || c.reports || c.analyzer {
			t.Errorf("Mismatched: wf %v, the Lean model reports %v, the analyzer reports %v; want false, false, false", c.wf, c.reports, c.analyzer)
		}
	}
	if found != 1 {
		t.Errorf("the Lean model judged %d returns of Mismatched, want 1", found)
	}
}

// leanExplainNotWF holds Prog.wf to the real SSA: a program that the model
// calls not well formed must have a reason that the proof states, the φs of
// u and s in two blocks, or an &T{} checked nil, which no run can pass. Any
// other program that fails Prog.wf is a φ the model did not expect.
func leanExplainNotWF(t *testing.T, cases []*leanCase, sources map[string]string) {
	t.Helper()
	notWF, unexplained := 0, 0
	for _, c := range cases {
		if c.wf || c.incoherent() || c.deadCheck() {
			continue
		}
		unexplained++
		if unexplained <= 5 {
			prog, _ := json.Marshal(c.prog)
			t.Errorf("%s.%s, line %d: Prog.wf fails, and the program is neither incoherent nor has a dead check\n%s\n%s",
				c.pkg, c.fn, c.line, sources[c.pkg+"."+c.fn], prog)
		}
	}
	for _, c := range cases {
		if !c.wf {
			notWF++
		}
	}
	if unexplained > 0 {
		t.Errorf("%d of %d programs that are not well formed have no reason", unexplained, notWF)
	}
	t.Logf("not well formed: %d, all of them incoherent or with a dead check", notWF)
}

// leanFloors fails the test when a shape that must be generated was not, and
// logs how many there were of each.
func leanFloors(t *testing.T, cases []*leanCase, skipped map[string]int) {
	t.Helper()
	counts := make(map[string]int)
	perFunc := make(map[string]int)
	for _, c := range cases {
		perFunc[c.pkg+"."+c.fn]++
		for _, s := range leanShapes {
			if s.has(c) {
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
	skippedTotal := 0
	for _, reason := range slices.Sorted(maps.Keys(skipped)) {
		skippedTotal += skipped[reason]
		t.Logf("skipped %5d: %s", skipped[reason], reason)
	}
	total := len(cases) + skippedTotal
	t.Logf("compared %d of %d programs, skipped %d", len(cases), total, skippedTotal)
	if len(cases) < leanMinCompared {
		t.Errorf("compared %d programs, want at least %d", len(cases), leanMinCompared)
	}
	if skippedTotal*100 > total*leanMaxSkippedPercent {
		t.Errorf("skipped %d of %d programs, want at most %d%%", skippedTotal, total, leanMaxSkippedPercent)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-66s %5d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d programs, want at least %d", name, n, min)
		}
	}
	for _, s := range leanShapes {
		floor(s.name, counts[s.name], s.min)
	}
	floor("function with several returns", several, leanMinSeveralReturns)
}

// leanMinSeveralReturns is how many functions must have more than one return
// compared. Observed: 5149.
const leanMinSeveralReturns = 1280

// leanShape is a kind of program the test must have compared, and how many
// times at least.
type leanShape struct {
	name string
	min  int
	has  func(c *leanCase) bool
}

var leanShapes = []leanShape{
	// observed 10682
	{"error results", 2600, func(c *leanCase) bool { return !c.boolS }},
	// observed 10854
	{"bool results", 2700, func(c *leanCase) bool { return c.boolS }},
	// observed 6827
	{"reported", 1700, func(c *leanCase) bool { return c.reports }},
	// observed 14709
	{"silent", 3600, func(c *leanCase) bool { return !c.reports }},
	// observed 963
	{"reported, a loop header φ takes a φ of another block", 240, func(c *leanCase) bool {
		return c.reports && c.loopPhiOfPhi()
	}},
	// observed 224
	{"reported, the nil and the bad value come from different arms or rounds", 56, func(c *leanCase) bool {
		return c.reports && c.twoRounds()
	}},
	// observed 370
	{"reported, the return is checked nil", 92, func(c *leanCase) bool {
		return c.reports && c.prog.RetCheck == "isNil"
	}},
	// observed 912
	{"the return is checked non-nil", 228, func(c *leanCase) bool { return c.prog.RetCheck == "notNil" }},
	// observed 44
	{"an edge is checked nil, reported", 11, func(c *leanCase) bool {
		return c.reports && c.anyU(func(e leanEdge) bool { return e.Ucheck == "isNil" })
	}},
	// observed 85
	{"an edge is checked nil, silent", 21, func(c *leanCase) bool {
		return !c.reports && c.anyU(func(e leanEdge) bool { return e.Ucheck == "isNil" })
	}},
	// observed 52
	{"an edge is checked non-nil, reported", 13, func(c *leanCase) bool {
		return c.reports && c.anyU(func(e leanEdge) bool { return e.Ucheck == "notNil" })
	}},
	// observed 132
	{"an edge is checked non-nil, silent", 33, func(c *leanCase) bool {
		return !c.reports && c.anyU(func(e leanEdge) bool { return e.Ucheck == "notNil" })
	}},
	// observed 27
	{"reported, a value from outside is checked nil on its edge", 6, func(c *leanCase) bool {
		return c.reports && c.anyU(func(e leanEdge) bool { return e.Uop.name == "out" && e.Ucheck == "isNil" })
	}},
	// observed 50
	{"silent, an &T{} is checked non-nil or a φ is checked nil on its edge", 12, func(c *leanCase) bool {
		return !c.reports && c.anyU(func(e leanEdge) bool {
			return e.Uop.name == "lit" && e.Ucheck == "notNil" || e.Uop.isPhi() && e.Ucheck == "isNil"
		})
	}},
	// observed 267
	{"silent, a nil and a bad value can both reach the return, with no checks", 66, func(c *leanCase) bool {
		return !c.reports && c.wf && c.independent()
	}},
	// observed 207
	{"reported, not well formed", 51, func(c *leanCase) bool { return c.reports && !c.wf }},
	// observed 126
	{"reported, u and s are φs of different blocks", 31, func(c *leanCase) bool {
		return c.reports && c.incoherent()
	}},
}

// anyU reports whether an edge into a block with a φ of u satisfies ok.
func (c *leanCase) anyU(ok func(leanEdge) bool) bool {
	for _, blk := range c.prog.Blocks {
		if blk.U && slices.ContainsFunc(blk.Edges, ok) {
			return true
		}
	}

	return false
}

// loopPhiOfPhi reports whether a loop header has a φ that takes a φ of
// another block.
func (c *leanCase) loopPhiOfPhi() bool {
	for i, blk := range c.prog.Blocks {
		for _, e := range blk.Edges {
			if blk.header && (blk.U && e.Uop.isPhi() && e.Uop.phi != i || blk.S && e.Sop.isPhi() && e.Sop.phi != i) {
				return true
			}
		}
	}

	return false
}

// twoRounds reports whether the return is two φs that no single edge gives a
// nil, or a value checked nil, and a bad value together. A pair that is
// reported then comes from more than one edge, as in a loop that goes round
// twice.
func (c *leanCase) twoRounds() bool {
	p := c.prog
	if !p.RetP.isPhi() || !p.RetS.isPhi() || p.RetCheck == "isNil" {
		return false
	}
	for _, blk := range p.Blocks {
		for _, e := range blk.Edges {
			if blk.U && blk.S && (e.Uop.name == "nil" || e.Ucheck == "isNil") && e.Sop.name == "bad" {
				return false
			}
		}
	}

	return true
}

// independent reports whether the program has no check, and a nil and a bad
// value each reach the return along some path, where a rule that did not
// pair them would report it.
func (c *leanCase) independent() bool {
	p := c.prog
	if p.RetCheck != "none" || c.anyU(func(e leanEdge) bool { return e.Ucheck != "none" }) {
		return false
	}

	return p.mayBeNil(p.RetP, make(map[int]bool)) && p.mayBeBad(p.RetS, make(map[int]bool))
}

func (p *leanProg) mayBeNil(r leanRef, seen map[int]bool) bool {
	if r.name == "nil" {
		return true
	}
	if !r.isPhi() || seen[r.phi] {
		return false
	}
	seen[r.phi] = true
	for _, e := range p.Blocks[r.phi].Edges {
		if p.mayBeNil(e.Uop, seen) {
			return true
		}
	}

	return false
}

func (p *leanProg) mayBeBad(r leanRef, seen map[int]bool) bool {
	if r.name == "bad" {
		return true
	}
	if !r.isPhi() || seen[r.phi] {
		return false
	}
	seen[r.phi] = true
	for _, e := range p.Blocks[r.phi].Edges {
		if p.mayBeBad(e.Sop, seen) {
			return true
		}
	}

	return false
}

// deadCheck reports whether an &T{} is checked nil, on an edge or at the
// return. The model calls that a path no run takes.
func (c *leanCase) deadCheck() bool {
	p := c.prog
	if p.RetP.name == "lit" && p.RetCheck == "isNil" {
		return true
	}

	return c.anyU(func(e leanEdge) bool { return e.Uop.name == "lit" && e.Ucheck == "isNil" })
}

// incoherent reports whether two φs that the rule pairs are of different
// blocks: the returned ones, or the two on one edge.
func (c *leanCase) incoherent() bool {
	p := c.prog
	if p.RetP.isPhi() && p.RetS.isPhi() && p.RetP.phi != p.RetS.phi {
		return true
	}
	for _, blk := range p.Blocks {
		for _, e := range blk.Edges {
			if blk.U && blk.S && e.Uop.isPhi() && e.Sop.isPhi() && e.Uop.phi != e.Sop.phi {
				return true
			}
		}
	}

	return false
}
