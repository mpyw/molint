//go:build leanmodel

// The differential test of the return-nil pairing rule: it reads the real SSA
// of generated functions into the Lean model of proof/Molint/Pairing, asks
// the model whether it reports each return, and holds the answer to what the
// analyzer reports at that return.
//
//declscope:namespace leanPairing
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
	// leanPairingPackages packages of leanPairingPerPackage functions each are generated.
	leanPairingPackages   = 150
	leanPairingPerPackage = 100
	// leanPairingMinCompared is how many programs the Lean model must have judged.
	// Observed: 21536.
	leanPairingMinCompared = 5000
	// leanPairingMaxSkippedPercent is the share of the programs the test may drop.
	// Observed: 33.
	leanPairingMaxSkippedPercent = 40
)

// leanPairingEdge is an incoming edge of a block, as proof/Main.lean reads it.
type leanPairingEdge struct {
	Pred   int     `json:"pred"`
	Uop    leanRef `json:"uop"`
	Ucheck string  `json:"ucheck"`
	Sop    leanRef `json:"sop"`
}

type leanPairingBlock struct {
	U     bool              `json:"u"`
	S     bool              `json:"s"`
	Edges []leanPairingEdge `json:"edges"`
	// header is set on a loop header. The model does not read it.
	header bool
}

// leanPairingProg is one return of a function, as the model reads it.
type leanPairingProg struct {
	Blocks   []leanPairingBlock `json:"blocks"`
	Ret      int                `json:"ret"`
	RetP     leanRef            `json:"retP"`
	RetCheck string             `json:"retCheck"`
	RetS     leanRef            `json:"retS"`
}

// leanPairingReturn is one return of a generated function: its program, or why the
// program is outside the model.
type leanPairingReturn struct {
	pos   token.Pos
	line  int
	fn    string
	boolS bool
	prog  *leanPairingProg
	skip  string
}

// leanPairingPackage is what the probe found in one package.
type leanPairingPackage struct {
	returns []leanPairingReturn
	// reported holds the positions where the analyzer reports return-nil.
	reported map[token.Pos]bool
}

type leanPairingSink struct {
	mu       sync.Mutex
	packages map[string]*leanPairingPackage
}

func (s *leanPairingSink) add(path string, p *leanPairingPackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanPairingProbe is an analyzer that runs molint on its own pass, with the
// reports captured, and reads each generated function from the same SSA.
func leanPairingProbe(sink *leanPairingSink) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanprobe",
		Doc:      "reads generated functions into the Lean model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanPairingPackage{reported: make(map[token.Pos]bool)}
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
					for _, r := range leanPairingReadFunc(fn) {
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

// leanPairingFn is what the reader knows of one function before it reads a return.
type leanPairingFn struct {
	fn *ssa.Function
	// boolS is true when the second result is a bool, false for an error.
	boolS bool
	// phiU and phiS are the φ of u and of s in each block, by block index.
	phiU, phiS []*ssa.Phi
	// values holds every value the function has: parameters, instructions,
	// and the operands of the instructions.
	values []ssa.Value
	blocks []leanPairingBlock
	// slots holds the check each value has where a φ of u takes it as an
	// operand. A value that is not a φ has the same in all of its slots.
	slots map[ssa.Value]string
}

// leanPairingReadFunc reads the SSA of fn into one program per return.
func leanPairingReadFunc(fn *ssa.Function) []leanPairingReturn {
	lf, skip := leanPairingScan(fn)
	var out []leanPairingReturn
	for _, b := range fn.Blocks {
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		r := leanPairingReturn{pos: ret.Pos(), fn: fn.Name(), boolS: leanIsBool(fn.Signature.Results().At(1).Type()), skip: skip}
		if skip == "" {
			r.prog, r.skip = lf.prog(ret)
		}
		out = append(out, r)
	}

	return out
}

// leanPairingScan reads what the returns of fn share: the φs, and the edges. The
// reason is not empty when the function is outside the model.
func leanPairingScan(fn *ssa.Function) (*leanPairingFn, string) {
	lf := &leanPairingFn{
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

// findPhis sets the φ of u and the φ of s of each block. A function with
// two of one kind in a block, or a φ of any other type, is outside the model.
func (lf *leanPairingFn) findPhis() string {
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
func (lf *leanPairingFn) readBlocks() string {
	for i, b := range lf.fn.Blocks {
		blk := leanPairingBlock{U: lf.phiU[i] != nil, S: lf.phiS[i] != nil, Edges: make([]leanPairingEdge, 0, len(b.Preds))}
		for _, pred := range b.Preds {
			blk.header = blk.header || b.Dominates(pred)
		}
		for k, pred := range b.Preds {
			e := leanPairingEdge{Pred: pred.Index, Uop: leanRef{name: "nil"}, Ucheck: "none", Sop: leanRef{name: "bad"}}
			if blk.U {
				v := lf.phiU[i].Edges[k]
				ref, skip := leanPairingPointer(v)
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
func (lf *leanPairingFn) holdEdges() string {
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
func (lf *leanPairingFn) checkedError(v ssa.Value) bool { return !lf.boolS && leanIsError(v.Type()) }

// hold records the check v has in one more slot. A value that is not a φ has
// one check, wherever the analyzer meets it.
func (lf *leanPairingFn) hold(v ssa.Value, check string) string {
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
func (lf *leanPairingFn) prog(ret *ssa.Return) (*leanPairingProg, string) {
	b := ret.Block()
	retP, skip := leanPairingPointer(ret.Results[0])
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

	return &leanPairingProg{Blocks: lf.blocks, Ret: b.Index, RetP: retP, RetCheck: check, RetS: retS}, ""
}

// leanPairingPointer is v as a value of u.
func leanPairingPointer(v ssa.Value) (leanRef, string) {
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
func (lf *leanPairingFn) second(v ssa.Value) (leanRef, string) {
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

// leanPairingCase is a program that was compared.
type leanPairingCase struct {
	pkg string
	leanPairingReturn
	// wf and reports are what the Lean model answers, and analyzer what the
	// analyzer does at the return.
	wf, reports, analyzer bool
}

type leanPairingAnswer struct {
	Wf      bool `json:"wf"`
	Reports bool `json:"reports"`
}

func TestPairingAgreesWithLean(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanPairingWriteSources(t, dir)
	sink := &leanPairingSink{packages: make(map[string]*leanPairingPackage)}
	analysistest.Run(t, dir, leanPairingProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, skipped := leanPairingCollect(t, sink, sources, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "pairing", "prog": c.prog}
	}
	mismatches := 0
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanPairingAnswer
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
	leanPairingFixed(t, cases)
	leanPairingExplainNotWF(t, cases, sources)
	leanPairingFloors(t, cases, skipped)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// leanPairingWriteSources writes the generated packages under dir, a GOPATH, and
// returns the source of each function by "package.function", and the import
// paths. The last package holds the fixed case.
func leanPairingWriteSources(t *testing.T, dir string) (map[string]string, []string) {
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
	for i := range leanPairingPackages {
		write(fmt.Sprintf("gen%02d", i), "", leanPairingGenerate(uint64(i+1), leanPairingPerPackage))
	}
	write("fixed", "", []leanFunc{{name: "Mismatched", text: leanPairingFixedSource}})

	return sources, paths
}

// leanPairingCollect lists the programs the model can read, in a fixed order, and
// counts the others by reason. It fails the test when a generated function
// went missing.
func leanPairingCollect(t *testing.T, sink *leanPairingSink, sources map[string]string, paths []string) ([]*leanPairingCase, map[string]int) {
	t.Helper()
	var cases []*leanPairingCase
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
			cases = append(cases, &leanPairingCase{pkg: path, leanPairingReturn: r})
		}
	}
	for name := range sources {
		if !seen[name] {
			t.Fatalf("the probe read no return of %s", name)
		}
	}

	return cases, skipped
}

// leanPairingFixed holds the known false positive: u and err are φs of two blocks,
// so the program is not coherent, and the rule reports it.
func leanPairingFixed(t *testing.T, cases []*leanPairingCase) {
	t.Helper()
	found := 0
	for _, c := range cases {
		if c.pkg != "fixed" {
			continue
		}
		found++
		prog, _ := json.Marshal(c.prog)
		t.Logf("Mismatched, as the model reads it: %s", prog)
		if c.wf || !c.reports || !c.analyzer {
			t.Errorf("Mismatched: wf %v, the Lean model reports %v, the analyzer reports %v; want false, true, true", c.wf, c.reports, c.analyzer)
		}
	}
	if found != 1 {
		t.Errorf("the Lean model judged %d returns of Mismatched, want 1", found)
	}
}

// leanPairingExplainNotWF holds Prog.wf to the real SSA: a program that the model
// calls not well formed must have a reason that the proof states, the φs of
// u and s in two blocks, or an &T{} checked nil, which no run can pass. Any
// other program that fails Prog.wf is a φ the model did not expect.
func leanPairingExplainNotWF(t *testing.T, cases []*leanPairingCase, sources map[string]string) {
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

// leanPairingFloors fails the test when a shape that must be generated was not, and
// logs how many there were of each.
func leanPairingFloors(t *testing.T, cases []*leanPairingCase, skipped map[string]int) {
	t.Helper()
	counts := make(map[string]int)
	perFunc := make(map[string]int)
	for _, c := range cases {
		perFunc[c.pkg+"."+c.fn]++
		for _, s := range leanPairingShapes {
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
	if len(cases) < leanPairingMinCompared {
		t.Errorf("compared %d programs, want at least %d", len(cases), leanPairingMinCompared)
	}
	if skippedTotal*100 > total*leanPairingMaxSkippedPercent {
		t.Errorf("skipped %d of %d programs, want at most %d%%", skippedTotal, total, leanPairingMaxSkippedPercent)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-66s %5d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d programs, want at least %d", name, n, min)
		}
	}
	for _, s := range leanPairingShapes {
		floor(s.name, counts[s.name], s.min)
	}
	floor("function with several returns", several, leanPairingMinSeveralReturns)
}

// leanPairingMinSeveralReturns is how many functions must have more than one return
// compared. Observed: 5149.
const leanPairingMinSeveralReturns = 1280

// leanPairingShape is a kind of program the test must have compared, and how many
// times at least.
type leanPairingShape struct {
	name string
	min  int
	has  func(c *leanPairingCase) bool
}

var leanPairingShapes = []leanPairingShape{
	// observed 10682
	{"error results", 2600, func(c *leanPairingCase) bool { return !c.boolS }},
	// observed 10854
	{"bool results", 2700, func(c *leanPairingCase) bool { return c.boolS }},
	// observed 6827
	{"reported", 1700, func(c *leanPairingCase) bool { return c.reports }},
	// observed 14709
	{"silent", 3600, func(c *leanPairingCase) bool { return !c.reports }},
	// observed 963
	{"reported, a loop header φ takes a φ of another block", 240, func(c *leanPairingCase) bool {
		return c.reports && c.loopPhiOfPhi()
	}},
	// observed 224
	{"reported, the nil and the bad value come from different arms or rounds", 56, func(c *leanPairingCase) bool {
		return c.reports && c.twoRounds()
	}},
	// observed 370
	{"reported, the return is checked nil", 92, func(c *leanPairingCase) bool {
		return c.reports && c.prog.RetCheck == "isNil"
	}},
	// observed 912
	{"the return is checked non-nil", 228, func(c *leanPairingCase) bool { return c.prog.RetCheck == "notNil" }},
	// observed 44
	{"an edge is checked nil, reported", 11, func(c *leanPairingCase) bool {
		return c.reports && c.anyU(func(e leanPairingEdge) bool { return e.Ucheck == "isNil" })
	}},
	// observed 85
	{"an edge is checked nil, silent", 21, func(c *leanPairingCase) bool {
		return !c.reports && c.anyU(func(e leanPairingEdge) bool { return e.Ucheck == "isNil" })
	}},
	// observed 52
	{"an edge is checked non-nil, reported", 13, func(c *leanPairingCase) bool {
		return c.reports && c.anyU(func(e leanPairingEdge) bool { return e.Ucheck == "notNil" })
	}},
	// observed 132
	{"an edge is checked non-nil, silent", 33, func(c *leanPairingCase) bool {
		return !c.reports && c.anyU(func(e leanPairingEdge) bool { return e.Ucheck == "notNil" })
	}},
	// observed 27
	{"reported, a value from outside is checked nil on its edge", 6, func(c *leanPairingCase) bool {
		return c.reports && c.anyU(func(e leanPairingEdge) bool { return e.Uop.name == "out" && e.Ucheck == "isNil" })
	}},
	// observed 50
	{"silent, an &T{} is checked non-nil or a φ is checked nil on its edge", 12, func(c *leanPairingCase) bool {
		return !c.reports && c.anyU(func(e leanPairingEdge) bool {
			return e.Uop.name == "lit" && e.Ucheck == "notNil" || e.Uop.isPhi() && e.Ucheck == "isNil"
		})
	}},
	// observed 267
	{"silent, a nil and a bad value can both reach the return, with no checks", 66, func(c *leanPairingCase) bool {
		return !c.reports && c.wf && c.independent()
	}},
	// observed 207
	{"reported, not well formed", 51, func(c *leanPairingCase) bool { return c.reports && !c.wf }},
	// observed 126
	{"reported, u and s are φs of different blocks", 31, func(c *leanPairingCase) bool {
		return c.reports && c.incoherent()
	}},
}

// anyU reports whether an edge into a block with a φ of u satisfies ok.
func (c *leanPairingCase) anyU(ok func(leanPairingEdge) bool) bool {
	for _, blk := range c.prog.Blocks {
		if blk.U && slices.ContainsFunc(blk.Edges, ok) {
			return true
		}
	}

	return false
}

// loopPhiOfPhi reports whether a loop header has a φ that takes a φ of
// another block.
func (c *leanPairingCase) loopPhiOfPhi() bool {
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
func (c *leanPairingCase) twoRounds() bool {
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
func (c *leanPairingCase) independent() bool {
	p := c.prog
	if p.RetCheck != "none" || c.anyU(func(e leanPairingEdge) bool { return e.Ucheck != "none" }) {
		return false
	}

	return p.mayBeNil(p.RetP, make(map[int]bool)) && p.mayBeBad(p.RetS, make(map[int]bool))
}

func (p *leanPairingProg) mayBeNil(r leanRef, seen map[int]bool) bool {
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

func (p *leanPairingProg) mayBeBad(r leanRef, seen map[int]bool) bool {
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
func (c *leanPairingCase) deadCheck() bool {
	p := c.prog
	if p.RetP.name == "lit" && p.RetCheck == "isNil" {
		return true
	}

	return c.anyU(func(e leanPairingEdge) bool { return e.Uop.name == "lit" && e.Ucheck == "isNil" })
}

// incoherent reports whether two φs that the rule pairs are of different
// blocks: the returned ones, or the two on one edge.
func (c *leanPairingCase) incoherent() bool {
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
