//go:build leanmodel

// The differential test of the loads of a variable that SSA does not lift: it
// reads the real SSA of generated functions into the Lean model of
// proof/Molint/LocalStore, asks the model whether it reports the load that a
// bare return, or a `return p`, makes, and holds the answer to what the
// analyzer reports at that return.
//
// The model is one variable p, any graph of blocks, and the events on p in
// each block: the Alloc, stores, and code that holds the address of p. The
// escape of the address is read from the referrers of the Alloc by code of
// its own, not by the analyzer's Tracer.followed, so the test holds the
// analyzer's idea of a followed variable to a second reading.
//
//declscope:namespace leanLocalStore
package internal

import (
	"encoding/json"
	"fmt"
	"go/token"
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
	// leanLocalStorePackages packages of leanLocalStorePerPackage random functions each are
	// generated, beside the packages of the spec shape.
	leanLocalStorePackages   = 60
	leanLocalStorePerPackage = 100
	// leanLocalStoreSpecPerPackage is how many functions of the spec shape one
	// package holds.
	leanLocalStoreSpecPerPackage = 800
	// leanLocalStoreMinCompared is how many programs the Lean model must have judged.
	// Observed: 20000.
	leanLocalStoreMinCompared = 16000
	// leanLocalStoreMaxSkippedPercent is the share of the functions the test may
	// drop. The generator writes nothing the model cannot read, so a skip
	// is a change of the SSA the test should look at.
	leanLocalStoreMaxSkippedPercent = 1
)

// leanLocalStoreEvent is one event on p, as proof/Main.lean reads it.
type leanLocalStoreEvent struct {
	K   string `json:"k"`
	Op  string `json:"op,omitempty"`
	Chk string `json:"chk,omitempty"`
	Eff string `json:"eff,omitempty"`
	// lit and addr say what a hold is, for the oracle: the literal that runs,
	// or a call that takes the address. They are not sent to the model.
	lit  *ssa.Function
	addr bool
}

type leanLocalStoreBlock struct {
	Preds  []int                 `json:"preds"`
	Events []leanLocalStoreEvent `json:"events"`
}

// leanLocalStoreProg is one load of a function, as the model reads it.
type leanLocalStoreProg struct {
	Blocks []leanLocalStoreBlock `json:"blocks"`
	Ret    int                   `json:"ret"`
	Pos    int                   `json:"pos"`
	Escape string                `json:"escape"`
}

// leanLocalStoreReturn is one return of a generated function: its program, or why the
// function is outside the model.
type leanLocalStoreReturn struct {
	pos  token.Pos
	line int
	fn   string
	prog *leanLocalStoreProg
	skip string
}

// leanLocalStorePackage is what the probe found in one package.
type leanLocalStorePackage struct {
	returns []leanLocalStoreReturn
	// reported holds the positions where the analyzer reports return-nil.
	reported map[token.Pos]bool
}

type leanLocalStoreSink struct {
	mu       sync.Mutex
	packages map[string]*leanLocalStorePackage
}

func (s *leanLocalStoreSink) add(path string, p *leanLocalStorePackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanLocalStoreProbe is an analyzer that runs molint on its own pass, with the
// reports captured, and reads each generated function from the same SSA.
// want holds the "package.function" names it reads.
func leanLocalStoreProbe(sink *leanLocalStoreSink, want map[string]bool) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanlsprobe",
		Doc:      "reads generated functions into the Lean model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanLocalStorePackage{reported: make(map[token.Pos]bool)}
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
				if fn.Parent() != nil || !want[pass.Pkg.Path()+"."+fn.Name()] {
					continue
				}
				for _, r := range leanLocalStoreReadFunc(fn) {
					r.line = pass.Fset.Position(r.pos).Line
					pkg.returns = append(pkg.returns, r)
				}
			}
			sink.add(pass.Pkg.Path(), pkg)

			return nil, nil
		},
	}
}

// leanLocalStoreVar is the name of the variable the generated functions keep in
// memory.
const leanLocalStoreVar = "p"

// leanLocalStoreRank orders the escapes by what they let code do to the variable.
var leanLocalStoreRank = map[string]int{"none": 0, "loadsOnly": 1, "storesInto": 2, "addrPassed": 3}

// leanLocalStoreEscapeOf reads how the address of a is used from its referrers: a
// load or a store of its own is no use, a function literal that captures it
// only loads it or stores into it, and anything else passes the address on.
// It does not read Tracer.followed, so that the analyzer's idea of a followed
// variable is held to a second reading of the SSA.
func leanLocalStoreEscapeOf(a *ssa.Alloc) string {
	kind := "none"
	up := func(k string) {
		if leanLocalStoreRank[k] > leanLocalStoreRank[kind] {
			kind = k
		}
	}
	for _, r := range *a.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
			// a load
		case *ssa.Store:
			if r.Val == ssa.Value(a) {
				up("addrPassed")
			}
		case *ssa.MakeClosure:
			fn := r.Fn.(*ssa.Function)
			for i, b := range r.Bindings {
				if b == ssa.Value(a) {
					up(leanLocalStoreLiteralEscape(fn.FreeVars[i]))
				}
			}
		default:
			up("addrPassed")
		}
	}

	return kind
}

// leanLocalStoreLiteralEscape is what a function literal does with the address it
// captured.
func leanLocalStoreLiteralEscape(fv *ssa.FreeVar) string {
	kind := "loadsOnly"
	for _, r := range *fv.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
		case *ssa.Store:
			if r.Val == ssa.Value(fv) {
				return "addrPassed"
			}
			kind = "storesInto"
		default:
			return "addrPassed"
		}
	}

	return kind
}

// leanLocalStoreOperand is v as an operand of a store into p.
func leanLocalStoreOperand(v ssa.Value) (string, string) {
	switch v := v.(type) {
	case *ssa.Const:
		if v.IsNil() {
			return "nil", ""
		}
	case *ssa.Alloc:
		return "lit", ""
	case *ssa.Call, *ssa.Parameter:
		return "out", ""
	}

	return "", fmt.Sprintf("a stored value of kind %T", v)
}

func leanLocalStoreCheck(st nilcheck.State) string {
	switch st {
	case nilcheck.Nil:
		return "isNil"
	case nilcheck.NonNil:
		return "notNil"
	}

	return "none"
}

// leanLocalStoreHolder is code that holds the address of p, and what it does to it.
type leanLocalStoreHolder struct {
	effect string
	lit    *ssa.Function
	addr   bool
}

// leanLocalStoreHolders finds what holds the address of a: the literals that capture
// it, as the closure values that make them, and the calls that take it. The
// effect of a literal is read from its body: it keeps p when it only loads it,
// and otherwise it stores the kind of value of its first store.
func leanLocalStoreHolders(fn *ssa.Function, a *ssa.Alloc) map[ssa.Value]leanLocalStoreHolder {
	out := make(map[ssa.Value]leanLocalStoreHolder)
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			mc, ok := in.(*ssa.MakeClosure)
			if !ok {
				continue
			}
			lit := mc.Fn.(*ssa.Function)
			for i, bound := range mc.Bindings {
				if bound != ssa.Value(a) {
					continue
				}
				effect := "keeps"
				for _, lb := range lit.Blocks {
					for _, lin := range lb.Instrs {
						if st, ok := lin.(*ssa.Store); ok && st.Addr == ssa.Value(lit.FreeVars[i]) && effect == "keeps" {
							op, _ := leanLocalStoreOperand(st.Val)
							effect = map[string]string{"nil": "setsNil", "lit": "setsLit", "out": "setsOut"}[op]
							if effect == "" {
								effect = "setsOut"
							}
						}
					}
				}
				out[mc] = leanLocalStoreHolder{effect: effect, lit: lit}
			}
		}
	}

	return out
}

// leanLocalStoreCallHolds reports whether a call runs code that holds the address of
// a: the call of a literal that captures it, or a call that takes it.
func leanLocalStoreCallHolds(c *ssa.CallCommon, a *ssa.Alloc, holders map[ssa.Value]leanLocalStoreHolder) (leanLocalStoreHolder, bool) {
	if h, ok := holders[c.Value]; ok {
		return h, true
	}
	if slices.Contains(c.Args, ssa.Value(a)) {
		return leanLocalStoreHolder{effect: "setsOut", addr: true}, true
	}

	return leanLocalStoreHolder{}, false
}

// leanLocalStoreReachable lists the blocks that the entry reaches, and numbers them in
// order. go/ssa keeps the recover block of a function with a defer, which no
// edge enters.
func leanLocalStoreReachable(fn *ssa.Function) (index map[*ssa.BasicBlock]int, order []*ssa.BasicBlock) {
	seen := make(map[*ssa.BasicBlock]bool)
	var visit func(b *ssa.BasicBlock)
	visit = func(b *ssa.BasicBlock) {
		if seen[b] {
			return
		}
		seen[b] = true
		for _, s := range b.Succs {
			visit(s)
		}
	}
	visit(fn.Blocks[0])
	index = make(map[*ssa.BasicBlock]int)
	for _, b := range fn.Blocks {
		if seen[b] {
			index[b] = len(order)
			order = append(order, b)
		}
	}

	return index, order
}

// leanLocalStoreReadFunc reads each load that a return of fn makes into the model.
func leanLocalStoreReadFunc(fn *ssa.Function) []leanLocalStoreReturn {
	var variable *ssa.Alloc
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if a, ok := in.(*ssa.Alloc); ok && a.Comment == leanLocalStoreVar {
				if variable != nil {
					return []leanLocalStoreReturn{{fn: fn.Name(), skip: "two variables named p"}}
				}
				variable = a
			}
		}
	}
	if variable == nil {
		return []leanLocalStoreReturn{{fn: fn.Name(), skip: "no variable p in memory"}}
	}
	holders := leanLocalStoreHolders(fn, variable)
	var defers []*ssa.Defer
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Defer:
				defers = append(defers, in)
			case *ssa.Go:
				return []leanLocalStoreReturn{{fn: fn.Name(), skip: "a go statement"}}
			}
		}
	}
	index, order := leanLocalStoreReachable(fn)
	escape := leanLocalStoreEscapeOf(variable)
	var blocks []leanLocalStoreBlock
	// loads maps each load that a return makes to its block and position.
	type load struct {
		ret *ssa.Return
		blk int
		pos int
	}
	var loads []load
	for _, b := range order {
		blk := leanLocalStoreBlock{Preds: []int{}, Events: []leanLocalStoreEvent{}}
		for _, p := range b.Preds {
			pi, ok := index[p]
			if !ok {
				return []leanLocalStoreReturn{{fn: fn.Name(), skip: "an edge from a block that nothing reaches"}}
			}
			blk.Preds = append(blk.Preds, pi)
		}
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Alloc:
				if in == variable {
					blk.Events = append(blk.Events, leanLocalStoreEvent{K: "alloc"})
				}
			case *ssa.Store:
				if in.Addr != ssa.Value(variable) {
					continue
				}
				op, skip := leanLocalStoreOperand(in.Val)
				if skip != "" {
					return []leanLocalStoreReturn{{fn: fn.Name(), skip: skip}}
				}
				chk := leanLocalStoreCheck(nilcheck.At(in.Val, b))
				blk.Events = append(blk.Events, leanLocalStoreEvent{K: "store", Op: op, Chk: chk})
			case *ssa.RunDefers:
				// The deferred calls run last first.
				for _, d := range slices.Backward(defers) {
					if h, ok := leanLocalStoreCallHolds(&d.Call, variable, holders); ok {
						blk.Events = append(blk.Events, leanLocalStoreEvent{K: "hold", Eff: h.effect, lit: h.lit, addr: h.addr})
					}
				}
			case *ssa.Call:
				if h, ok := leanLocalStoreCallHolds(&in.Call, variable, holders); ok {
					blk.Events = append(blk.Events, leanLocalStoreEvent{K: "hold", Eff: h.effect, lit: h.lit, addr: h.addr})
				}
			case *ssa.Return:
				if len(in.Results) != 1 || !in.Pos().IsValid() {
					continue
				}
				ld, ok := in.Results[0].(*ssa.UnOp)
				if !ok || ld.X != ssa.Value(variable) {
					continue
				}
				loads = append(loads, load{ret: in, blk: len(blocks), pos: len(blk.Events)})
			}
		}
		blocks = append(blocks, blk)
	}
	var out []leanLocalStoreReturn
	for _, l := range loads {
		out = append(out, leanLocalStoreReturn{
			fn: fn.Name(), pos: l.ret.Pos(),
			prog: &leanLocalStoreProg{Blocks: blocks, Ret: l.blk, Pos: l.pos, Escape: escape},
		})
	}
	if len(out) == 0 {
		return []leanLocalStoreReturn{{fn: fn.Name(), skip: "no return loads p"}}
	}

	return out
}

// leanLocalStoreCase is a program that was compared.
type leanLocalStoreCase struct {
	pkg string
	leanLocalStoreReturn
	answer   leanLocalStoreAnswer
	analyzer bool
}

type leanLocalStoreAnswer struct {
	Wf         bool     `json:"wf"`
	Failed     []string `json:"failed"`
	Followed   bool     `json:"followed"`
	NilReaches bool     `json:"nilReaches"`
	Reports    bool     `json:"reports"`
}

func TestLocalStoreAgreesWithLean(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanLocalStoreWriteSources(t, dir)
	want := make(map[string]bool, len(sources))
	for name := range sources {
		want[name] = true
	}
	sink := &leanLocalStoreSink{packages: make(map[string]*leanLocalStorePackage)}
	analysistest.Run(t, dir, leanLocalStoreProbe(sink, want), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, skipped := leanLocalStoreCollect(t, sink, sources, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "localstore", "prog": c.prog}
	}
	mismatches := 0
	for i, raw := range leanmodel.Ask(t, requests) {
		c := cases[i]
		if err := json.Unmarshal(raw, &c.answer); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c.analyzer = sink.packages[c.pkg].reported[c.pos]
		if c.analyzer != c.answer.Reports {
			mismatches++
			if mismatches <= 5 {
				prog, _ := json.Marshal(c.prog)
				t.Errorf("%s.%s, line %d: the analyzer reports return-nil %v, the Lean model %v (followed %v, a nil reaches %v)\n%s\n%s",
					c.pkg, c.fn, c.line, c.analyzer, c.answer.Reports, c.answer.Followed, c.answer.NilReaches,
					sources[c.pkg+"."+c.fn], prog)
			}
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d programs differ", mismatches, len(cases))
	}
	leanLocalStoreFixedCases(t, cases)
	leanLocalStoreExplainNotWF(t, cases, sources)
	leanLocalStoreFloors(t, cases, skipped, sources)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// leanLocalStoreWriteSources writes the generated packages under dir, a GOPATH, and
// returns the source of each function by "package.function", and the import
// paths.
func leanLocalStoreWriteSources(t *testing.T, dir string) (map[string]string, []string) {
	t.Helper()
	sources := make(map[string]string)
	var paths []string
	write := func(name string, funcs []leanLocalStoreFunc) {
		var sb strings.Builder
		fmt.Fprintf(&sb, leanLocalStoreHeader, name)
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
	spec := leanLocalStoreSpecAll()
	for i := 0; i*leanLocalStoreSpecPerPackage < len(spec); i++ {
		var funcs []leanLocalStoreFunc
		for j, s := range spec[i*leanLocalStoreSpecPerPackage : min((i+1)*leanLocalStoreSpecPerPackage, len(spec))] {
			name := fmt.Sprintf("LSS%d", i*leanLocalStoreSpecPerPackage+j)
			funcs = append(funcs, leanLocalStoreFunc{name: name, text: s.text(name)})
		}
		write(fmt.Sprintf("spec%02d", i), funcs)
	}
	for i := range leanLocalStorePackages {
		write(fmt.Sprintf("gen%02d", i), leanLocalStoreGenerate(uint64(i+1), leanLocalStorePerPackage))
	}
	var fixed []leanLocalStoreFunc
	for _, f := range leanLocalStoreFixed {
		fixed = append(fixed, leanLocalStoreFunc{name: f.name, text: f.text})
	}
	write("fixed", fixed)

	return sources, paths
}

// leanLocalStoreCollect lists the programs the model can read, in a fixed order, and
// counts the others by reason. It fails the test when a generated function
// went missing.
func leanLocalStoreCollect(t *testing.T, sink *leanLocalStoreSink, sources map[string]string, paths []string) ([]*leanLocalStoreCase, map[string]int) {
	t.Helper()
	var cases []*leanLocalStoreCase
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
				if skipped[r.skip] == 1 {
					t.Logf("first skipped (%s): %s.%s\n%s", r.skip, path, r.fn, sources[path+"."+r.fn])
				}
				continue
			}
			cases = append(cases, &leanLocalStoreCase{pkg: path, leanLocalStoreReturn: r})
		}
	}
	for name := range sources {
		if !seen[name] {
			t.Fatalf("the probe read no function %s", name)
		}
	}

	return cases, skipped
}

// leanLocalStoreFixedCases holds the analyzer to what the theorems of Counter.lean
// say of their programs, as Go functions, and to the verdict on the others.
func leanLocalStoreFixedCases(t *testing.T, cases []*leanLocalStoreCase) {
	t.Helper()
	want := make(map[string]bool)
	for _, f := range leanLocalStoreFixed {
		want[f.name] = f.reported
	}
	found := make(map[string]bool)
	for _, c := range cases {
		if c.pkg != "fixed" {
			continue
		}
		found[c.fn] = true
		prog, _ := json.Marshal(c.prog)
		t.Logf("%s, as the model reads it (wf %v): %s", c.fn, c.answer.Wf, prog)
		if c.analyzer != want[c.fn] || c.answer.Reports != want[c.fn] {
			t.Errorf("%s: the analyzer reports %v and the Lean model %v, the theorem says %v", c.fn, c.analyzer, c.answer.Reports, want[c.fn])
		}
	}
	for _, f := range leanLocalStoreFixed {
		if !found[f.name] {
			t.Errorf("%s: the model judged no return", f.name)
		}
	}
}

// leanLocalStoreDeadCheck reports whether a store of an &T{} is checked nil, a check
// that no run passes.
func (c *leanLocalStoreCase) deadCheck() bool {
	for _, blk := range c.prog.Blocks {
		for _, e := range blk.Events {
			if e.K == "store" && e.Op == "lit" && e.Chk == "isNil" {
				return true
			}
		}
	}

	return false
}

// leanLocalStoreExplainNotWF holds Prog.wf to the real SSA: a program that the model
// calls not well formed must have a reason that the proof states, a store of
// an &T{} checked nil (dead_check_unsound). Any other program that fails
// Prog.wf is a shape the model did not expect.
func leanLocalStoreExplainNotWF(t *testing.T, cases []*leanLocalStoreCase, sources map[string]string) {
	t.Helper()
	notWF, unexplained := 0, 0
	for _, c := range cases {
		if c.answer.Wf {
			continue
		}
		notWF++
		if c.deadCheck() && slices.Equal(c.answer.Failed, []string{"deadCheck"}) {
			continue
		}
		unexplained++
		if unexplained <= 5 {
			prog, _ := json.Marshal(c.prog)
			t.Errorf("%s.%s, line %d: Prog.wf fails on %v, which is not a dead check\n%s\n%s",
				c.pkg, c.fn, c.line, c.answer.Failed, sources[c.pkg+"."+c.fn], prog)
		}
	}
	if unexplained > 0 {
		t.Errorf("%d of %d programs that are not well formed have no reason", unexplained, notWF)
	}
	t.Logf("not well formed: %d, all of them a store of an &T{} checked nil", notWF)
}

// hasCycle reports whether the graph has a cycle: a loop.
func (p *leanLocalStoreProg) hasCycle() bool {
	const (
		white = iota
		grey
		black
	)
	succs := make([][]int, len(p.Blocks))
	for b, blk := range p.Blocks {
		for _, pred := range blk.Preds {
			succs[pred] = append(succs[pred], b)
		}
	}
	state := make([]int, len(p.Blocks))
	var visit func(b int) bool
	visit = func(b int) bool {
		state[b] = grey
		for _, s := range succs[b] {
			if state[s] == grey || state[s] == white && visit(s) {
				return true
			}
		}
		state[b] = black

		return false
	}
	for b := range p.Blocks {
		if state[b] == white && visit(b) {
			return true
		}
	}

	return false
}

// events lists every event of the program, with the block it is in.
func (p *leanLocalStoreProg) any(ok func(blk int, e leanLocalStoreEvent) bool) bool {
	for b, blk := range p.Blocks {
		for _, e := range blk.Events {
			if ok(b, e) {
				return true
			}
		}
	}

	return false
}

// nilStoreInArm reports whether a block that is not the entry stores the nil
// constant.
func (p *leanLocalStoreProg) nilStoreAfterEntry() bool {
	return p.any(func(b int, e leanLocalStoreEvent) bool { return b != 0 && e.K == "store" && e.Op == "nil" })
}

// storeBeforeLoad reports whether a store comes before the load in its block.
func (p *leanLocalStoreProg) storeBeforeLoad() bool {
	for _, e := range p.Blocks[p.Ret].Events[:p.Pos] {
		if e.K == "store" || e.K == "alloc" {
			return true
		}
	}

	return false
}

// holdBeforeLoad reports whether code that holds the address runs before the
// load in its block, as a deferred literal does at the RunDefers of a return.
func (p *leanLocalStoreProg) holdBeforeLoad() bool {
	for _, e := range p.Blocks[p.Ret].Events[:p.Pos] {
		if e.K == "hold" {
			return true
		}
	}

	return false
}

// leanLocalStoreShape is a kind of program the test must have compared, and how many
// times at least.
type leanLocalStoreShape struct {
	name string
	min  int
	has  func(c *leanLocalStoreCase, source string) bool
}

var leanLocalStoreShapes = []leanLocalStoreShape{
	// observed 0
	{"no escape", 2000, func(c *leanLocalStoreCase, _ string) bool { return c.prog.Escape == "none" }},
	{"the address is only loaded by a literal", 2000, func(c *leanLocalStoreCase, _ string) bool { return c.prog.Escape == "loadsOnly" }},
	{"a literal stores into the variable", 2000, func(c *leanLocalStoreCase, _ string) bool { return c.prog.Escape == "storesInto" }},
	{"the address is passed on", 2000, func(c *leanLocalStoreCase, _ string) bool { return c.prog.Escape == "addrPassed" }},
	{"reported", 2000, func(c *leanLocalStoreCase, _ string) bool { return c.answer.Reports }},
	{"silent", 2000, func(c *leanLocalStoreCase, _ string) bool { return !c.answer.Reports }},
	{"a loop, reported", 500, func(c *leanLocalStoreCase, _ string) bool { return c.prog.hasCycle() && c.answer.Reports }},
	{"a loop, silent", 500, func(c *leanLocalStoreCase, _ string) bool { return c.prog.hasCycle() && !c.answer.Reports }},
	{"no loop, reported", 500, func(c *leanLocalStoreCase, _ string) bool { return !c.prog.hasCycle() && c.answer.Reports }},
	{"no loop, silent", 500, func(c *leanLocalStoreCase, _ string) bool { return !c.prog.hasCycle() && !c.answer.Reports }},
	{"followed, a nil reaches the load: reported", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.answer.Followed && c.answer.NilReaches
	}},
	{"followed, no nil reaches the load: silent", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.answer.Followed && !c.answer.NilReaches
	}},
	{"a literal that stores: a nil reaches, silent because it is not followed", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.Escape == "storesInto" && c.answer.NilReaches && !c.answer.Reports
	}},
	{"an address passed on: a nil reaches, silent because it is not followed", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.Escape == "addrPassed" && c.answer.NilReaches && !c.answer.Reports
	}},
	{"a literal that only loads: a nil reaches, reported", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.Escape == "loadsOnly" && c.answer.Reports
	}},
	{"an arm after the entry stores nil, reported", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.answer.Reports && c.prog.nilStoreAfterEntry()
	}},
	{"a store before the load in its block, reported", 200, func(c *leanLocalStoreCase, _ string) bool {
		return c.answer.Reports && c.prog.storeBeforeLoad()
	}},
	{"a store before the load in its block, silent", 200, func(c *leanLocalStoreCase, _ string) bool {
		return !c.answer.Reports && c.prog.storeBeforeLoad()
	}},
	{"code that holds the address runs before the load, as a deferred literal does", 2000, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.holdBeforeLoad()
	}},
	{"code that holds the address runs in the body", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.any(func(b int, e leanLocalStoreEvent) bool { return e.K == "hold" && b != c.prog.Ret })
	}},
	{"a named result, a bare return", 2000, func(c *leanLocalStoreCase, s string) bool { return strings.Contains(s, "(p *T) {") }},
	{"a local that a literal captures, return p", 500, func(c *leanLocalStoreCase, s string) bool { return !strings.Contains(s, "(p *T) {") }},
	{"a value from outside is checked nil, reported", 20, func(c *leanLocalStoreCase, _ string) bool {
		return c.answer.Reports && c.prog.any(func(_ int, e leanLocalStoreEvent) bool { return e.K == "store" && e.Op == "out" && e.Chk == "isNil" })
	}},
	{"a value from outside is checked non-nil", 20, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.any(func(_ int, e leanLocalStoreEvent) bool { return e.K == "store" && e.Op == "out" && e.Chk == "notNil" })
	}},
	{"a value from outside is stored, with no check", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.any(func(_ int, e leanLocalStoreEvent) bool { return e.K == "store" && e.Op == "out" && e.Chk == "none" })
	}},
	{"an &T{} is checked nil, a check no run passes: not well formed, reported", 10, func(c *leanLocalStoreCase, _ string) bool {
		return !c.answer.Wf && c.answer.Reports
	}},
	{"a nil constant is stored", 500, func(c *leanLocalStoreCase, _ string) bool {
		return c.prog.any(func(_ int, e leanLocalStoreEvent) bool { return e.K == "store" && e.Op == "nil" })
	}},
}

// leanLocalStoreFloors fails the test when a shape that must be generated was not, and
// logs how many there were of each.
func leanLocalStoreFloors(t *testing.T, cases []*leanLocalStoreCase, skipped map[string]int, sources map[string]string) {
	t.Helper()
	counts := make(map[string]int)
	perFunc := make(map[string]int)
	for _, c := range cases {
		key := c.pkg + "." + c.fn
		perFunc[key]++
		for _, s := range leanLocalStoreShapes {
			if s.has(c, sources[key]) {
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
	total := len(sources)
	t.Logf("compared %d programs of %d functions, skipped %d", len(cases), total, skippedTotal)
	if len(cases) < leanLocalStoreMinCompared {
		t.Errorf("compared %d programs, want at least %d", len(cases), leanLocalStoreMinCompared)
	}
	if skippedTotal*100 > total*leanLocalStoreMaxSkippedPercent {
		t.Errorf("skipped %d of %d functions, want at most %d%%", skippedTotal, total, leanLocalStoreMaxSkippedPercent)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-80s %6d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d programs, want at least %d", name, n, min)
		}
	}
	for _, s := range leanLocalStoreShapes {
		floor(s.name, counts[s.name], s.min)
	}
	floor("function with several judged returns", several, 100)
}
