//go:build leanmodel

// The differential test of result-zero after the address escapes: it reads
// the real SSA of generated functions into the Lean model of
// proof/Molint/ResultZeroEscape, asks the model which stores it reports, and
// holds the answer to what checkResultZero reports at each store into the
// variable.
//
//declscope:namespace leanEscape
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
	"strings"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/rule"
)

const (
	// leanEscapeRandomPackages packages of leanEscapePerPackage random functions
	// each are generated, besides the families that are listed in full.
	leanEscapeRandomPackages = 12
	leanEscapePerPackage     = 100
	// leanEscapeMaxSkippedPercent is the share of the functions the test may
	// drop, those whose variable is lifted included.
	leanEscapeMaxSkippedPercent = 15
)

// leanEscapeMo is where the stub of samber/mo that the analyzer's own tests use
// is read from, relative to this package.
const leanEscapeMo = "../testdata/src/github.com/samber/mo"

// leanEscapeBlock is a block, as proof/Main.lean reads it.
type leanEscapeBlock struct {
	Ops   []string `json:"ops"`
	Preds []int    `json:"preds"`
}

type leanEscapeProg struct {
	Blocks []leanEscapeBlock `json:"blocks"`
}

// leanEscapeRead is one generated function as the probe read it.
type leanEscapeRead struct {
	pkg, name string
	prog      *leanEscapeProg
	// skip is why the function is outside the model, and bad that the SSA
	// breaks something the model assumes of it.
	skip, bad string
	// stores holds the position of the store at each slot (block, index).
	stores map[[2]int]token.Pos
	// start is the line of the function, and readLine and storeLine the line
	// of each read and of each store at a slot. cost is how many choices the
	// instruction at each slot makes: a branch, and code that may run. The
	// oracle (oracle_resultzero_escape_lean_test.go) reads these.
	start               int
	readLine, storeLine map[[2]int]int
	cost                [][]int
	// escapes is whether the program takes the address out.
	escapes bool
	// selfCopy is whether the function stores r into itself, as `x := r; r = x`
	// does and as a return of r does in a function whose result is named. The
	// model reads such a store as a store of another value on purpose, and a
	// real one leaves what r holds, so the oracle leaves such a function out.
	selfCopy bool
	// lo and hi bound the function in the file.
	lo, hi token.Pos
}

// leanEscapePackage is what the probe found in one package.
type leanEscapePackage struct {
	fns []leanEscapeRead
	// reported holds the positions where result-zero reports.
	reported map[token.Pos]bool
}

type leanEscapeSink struct {
	mu       sync.Mutex
	packages map[string]*leanEscapePackage
}

func (s *leanEscapeSink) add(path string, p *leanEscapePackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanEscapeProbe runs molint on its own pass, with the result-zero reports
// captured, and reads each generated function from the same SSA.
func leanEscapeProbe(sink *leanEscapeSink) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanescprobe",
		Doc:      "reads generated functions into the Lean model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanEscapePackage{reported: make(map[token.Pos]bool)}
			molint := *pass
			molint.Report = func(d analysis.Diagnostic) {
				if strings.HasSuffix(d.Message, " ["+string(rule.ResultZero)+"]") {
					pkg.reported[d.Pos] = true
				}
			}
			if _, err := Run(&molint, Config{On: rule.OnByDefault}); err != nil {
				return nil, err
			}
			for _, fn := range info.SrcFuncs {
				if fn.Parent() == nil && strings.HasPrefix(fn.Name(), "RZ") {
					pkg.fns = append(pkg.fns, leanEscapeReadFunc(pass.Pkg.Path(), fn))
				}
			}
			sink.add(pass.Pkg.Path(), pkg)

			return nil, nil
		},
	}
}

// leanEscapeReadFunc reads the SSA of fn into one program, for the variable `r`.
func leanEscapeReadFunc(pkg string, fn *ssa.Function) leanEscapeRead {
	r := leanEscapeRead{
		pkg: pkg, name: fn.Name(), stores: make(map[[2]int]token.Pos),
		readLine: make(map[[2]int]int), storeLine: make(map[[2]int]int),
	}
	line := func(p token.Pos) int { return fn.Prog.Fset.Position(p).Line }
	r.lo, r.hi = fn.Syntax().Pos(), fn.Syntax().End()
	r.start = line(fn.Pos())
	var allocs []*ssa.Alloc
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if a, ok := in.(*ssa.Alloc); ok && a.Comment == "r" {
				allocs = append(allocs, a)
			}
		}
	}
	if len(allocs) != 1 {
		r.skip = fmt.Sprintf("%d allocations of r: its address is not taken", len(allocs))

		return r
	}
	a := allocs[0]
	// The recover block of a function with a defer has no predecessor, and
	// the walk of the rule finds nothing from it. The model leaves it out.
	idx := make(map[*ssa.BasicBlock]int)
	var blocks []*ssa.BasicBlock
	for _, b := range fn.Blocks {
		if b != fn.Recover {
			idx[b] = len(blocks)
			blocks = append(blocks, b)
		}
	}
	if r.bad = leanEscapeEdges(fn); r.bad != "" {
		return r
	}
	prog := &leanEscapeProg{}
	seenPos := make(map[token.Pos]bool)
	// The store-back of a self-copy, such as the one a return with a defer
	// makes, has the position of the return, and the rule reports a zero
	// that is returned there too. It is told from the other report only when
	// the address has escaped: then the rule reports no zero that is returned.
	backs := make(map[[2]int]token.Pos)
	escapes := false
	for bi, b := range blocks {
		blk := leanEscapeBlock{Ops: []string{}, Preds: []int{}}
		costs := []int{}
		for _, p := range b.Preds {
			pi, ok := idx[p]
			if !ok {
				r.bad = "a predecessor is the recover block"

				return r
			}
			blk.Preds = append(blk.Preds, pi)
		}
		start := 0
		if b == fn.Blocks[0] && a.Block() == b {
			// What runs before the allocation cannot touch r.
			start = slices.Index(b.Instrs, ssa.Instruction(a))
		}
		for _, in := range b.Instrs[start:] {
			op, skip := leanEscapeOp(a, in)
			if skip != "" {
				r.skip = skip

				return r
			}
			if st, ok := in.(*ssa.Store); ok && st.Addr == a {
				if seenPos[st.Pos()] {
					r.skip = "two stores into r at one position"

					return r
				}
				seenPos[st.Pos()] = true
				if v, isLoad := st.Val.(*ssa.UnOp); isLoad && v.X == a {
					backs[[2]int{bi, len(blk.Ops)}] = st.Pos()
				} else {
					r.stores[[2]int{bi, len(blk.Ops)}] = st.Pos()
				}
			}
			escapes = escapes || op == "hold" || op == "pass"
			if op == "read" {
				r.readLine[[2]int{bi, len(blk.Ops)}] = leanEscapeReadLine(b, in, line)
			}
			_, branch := in.(*ssa.If)
			costs = append(costs, leanEscapeCost(op, branch))
			blk.Ops = append(blk.Ops, op)
		}
		prog.Blocks = append(prog.Blocks, blk)
		r.cost = append(r.cost, costs)
	}
	if escapes {
		maps.Copy(r.stores, backs)
	}
	for slot, pos := range r.stores {
		r.storeLine[slot] = line(pos)
	}
	r.prog = prog
	r.escapes = escapes
	r.selfCopy = len(backs) > 0

	return r
}

// leanEscapeReadLine is the line of a read. The load of a named result at a
// return has no position, and the return that follows it has the line.
func leanEscapeReadLine(b *ssa.BasicBlock, load ssa.Instruction, line func(token.Pos) int) int {
	if load.Pos().IsValid() {
		return line(load.Pos())
	}
	if last := b.Instrs[len(b.Instrs)-1]; last.Pos().IsValid() {
		return line(last.Pos())
	}

	return 0
}

// leanEscapeCost is how many choices an instruction makes in a run: a branch is
// one, and so is each instruction that runs code, since what that code does to
// r is a choice once the address is out.
func leanEscapeCost(op string, branch bool) int {
	if branch || op == "call" || op == "pass" {
		return 1
	}

	return 0
}

// leanEscapeEdges checks the edges the model assumes: Preds and Succs list the
// same edges, as many times each.
func leanEscapeEdges(fn *ssa.Function) string {
	count := func(list []*ssa.BasicBlock, b *ssa.BasicBlock) int {
		n := 0
		for _, x := range list {
			if x == b {
				n++
			}
		}

		return n
	}
	for _, b := range fn.Blocks {
		for _, p := range b.Preds {
			if count(b.Preds, p) != count(p.Succs, b) {
				return "Preds and Succs list an edge differently"
			}
		}
		for _, s := range b.Succs {
			if count(s.Preds, b) != count(b.Succs, s) {
				return "Succs and Preds list an edge differently"
			}
		}
	}

	return ""
}

// leanEscapePlainBuiltins are the builtins that run no code of the program.
var leanEscapePlainBuiltins = []string{"append", "cap", "complex", "copy", "imag", "len", "max", "min", "real"}

// leanEscapeOp is what the instruction is to the model, for the variable a.
func leanEscapeOp(a *ssa.Alloc, in ssa.Instruction) (string, string) {
	usesA := false
	for _, p := range in.Operands(nil) {
		usesA = usesA || (p != nil && *p == ssa.Value(a))
	}
	switch in := in.(type) {
	case *ssa.Alloc:
		if in == a {
			return "alloc", ""
		}
	case *ssa.Store:
		switch {
		case in.Addr == a:
			return leanEscapeStored(a, in.Val)
		case in.Val == a:
			return "hold", ""
		case leanEscapeMayWrite(a, in.Addr):
			return "call", ""
		}
	case *ssa.UnOp:
		switch {
		case in.Op == token.ARROW:
			return "call", ""
		case in.X == a && leanEscapeOnlyFeedsStores(a, in):
			return "plain", ""
		case in.X == a:
			return "read", ""
		}
	case *ssa.Call:
		if b, ok := in.Call.Value.(*ssa.Builtin); ok && slices.Contains(leanEscapePlainBuiltins, b.Name()) {
			break
		}

		return leanEscapeCall(usesA), ""
	case *ssa.Go, *ssa.Defer:
		return leanEscapeCall(usesA), ""
	case *ssa.RunDefers, *ssa.Send, *ssa.Select:
		return "call", ""
	case *ssa.Phi:
		// A φ-node that takes the address carries it on: in a loop with no
		// condition, the address of the round before, at the top of the
		// block that makes r again.
		if usesA {
			return "hold", ""
		}
	case *ssa.MakeClosure:
		// Making a closure runs no code. It takes the address out when the
		// literal does more with it than load through it.
		if i := slices.Index(in.Bindings, ssa.Value(a)); i >= 0 && leanEscapeCapturesAddress(in.Fn.(*ssa.Function).FreeVars[i]) {
			return "hold", ""
		}

		return "plain", ""
	case *ssa.ChangeInterface, *ssa.ChangeType, *ssa.Convert, *ssa.DebugRef, *ssa.Extract,
		*ssa.Field, *ssa.FieldAddr, *ssa.If, *ssa.Index, *ssa.IndexAddr, *ssa.Jump,
		*ssa.Lookup, *ssa.MakeChan, *ssa.MakeInterface, *ssa.MakeMap, *ssa.MakeSlice,
		*ssa.MapUpdate, *ssa.MultiConvert, *ssa.Next, *ssa.Panic, *ssa.Range,
		*ssa.Return, *ssa.Slice, *ssa.SliceToArrayPointer, *ssa.TypeAssert, *ssa.BinOp:
	default:
		return "", fmt.Sprintf("an instruction of kind %T", in)
	}
	if usesA {
		return "", fmt.Sprintf("an instruction of kind %T takes the address of r", in)
	}

	return "plain", ""
}

func leanEscapeCall(usesA bool) string {
	if usesA {
		return "pass"
	}

	return "call"
}

// leanEscapeStored reads the value a store puts into r. A zero constant is the
// zero Result. A call's result, and a copy of r, are not.
func leanEscapeStored(a *ssa.Alloc, v ssa.Value) (string, string) {
	switch v := v.(type) {
	case *ssa.Const:
		if v.Value == nil {
			return "storeZero", ""
		}
	case *ssa.Call:
		return "storeOther", ""
	case *ssa.UnOp:
		if v.X == a {
			return "storeOther", ""
		}
	}

	return "", fmt.Sprintf("a stored value of kind %T", v)
}

// leanEscapeMayWrite reports whether a store through addr may write r: a
// pointer of r's type that is not a variable, a global, a field or an
// element.
func leanEscapeMayWrite(a *ssa.Alloc, addr ssa.Value) bool {
	switch addr.(type) {
	case *ssa.Alloc, *ssa.Global, *ssa.FieldAddr, *ssa.IndexAddr:
		return false
	}

	return types.Identical(addr.Type(), a.Type())
}

// leanEscapeOnlyFeedsStores reports whether the load is used only to store r
// back into r, which is no use of the value.
func leanEscapeOnlyFeedsStores(a *ssa.Alloc, load *ssa.UnOp) bool {
	refs := *load.Referrers()
	for _, r := range refs {
		if st, ok := r.(*ssa.Store); !ok || st.Addr != a {
			return false
		}
	}

	return len(refs) > 0
}

// leanEscapeCapturesAddress reports whether a function literal does more with
// a captured pointer than load through it.
func leanEscapeCapturesAddress(v *ssa.FreeVar) bool {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
			if r.Op != token.MUL {
				return true
			}
		case *ssa.MakeClosure:
			for i, b := range r.Bindings {
				if b == ssa.Value(v) && leanEscapeCapturesAddress(r.Fn.(*ssa.Function).FreeVars[i]) {
					return true
				}
			}
		default:
			return true
		}
	}

	return false
}

// leanEscapeCase is a function that was compared.
type leanEscapeCase struct {
	leanEscapeRead
	f leanEscapeFunc
	// wf and model are what the Lean model answers, and goReported what the
	// analyzer reports, by slot.
	wf         bool
	model      map[[2]int]bool
	goReported map[[2]int]bool
}

type leanEscapeAnswer struct {
	Wf       bool     `json:"wf"`
	Reported [][2]int `json:"reported"`
}

func TestResultZeroEscapeAgreesWithLean(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	leanEscapeSetup(t, dir)
	pkgs := leanEscapePackages(leanEscapeRandomPackages, leanEscapePerPackage)
	funcs, paths := leanEscapeWriteSources(t, dir, pkgs)
	sink := &leanEscapeSink{packages: make(map[string]*leanEscapePackage)}
	analysistest.Run(t, dir, leanEscapeProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	t.Logf("the analyzer took %s for %d packages", time.Since(start).Round(time.Millisecond), len(paths))
	cases, skipped := leanEscapeCollect(t, sink, funcs, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "resultzeroescape", "prog": c.prog}
	}
	mismatches := 0
	askStart := time.Now()
	answers := leanmodel.Ask(t, requests)
	t.Logf("the Lean model took %s for %d programs", time.Since(askStart).Round(time.Millisecond), len(requests))
	for i, raw := range answers {
		var a leanEscapeAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c := cases[i]
		c.wf = a.Wf
		c.model = make(map[[2]int]bool)
		for _, s := range a.Reported {
			c.model[s] = true
		}
		c.goReported = make(map[[2]int]bool)
		for slot, pos := range c.stores {
			c.goReported[slot] = sink.packages[c.pkg].reported[pos]
		}
		if why := leanEscapeDiffers(c); why != "" {
			mismatches++
			if mismatches <= 5 {
				prog, _ := json.Marshal(c.prog)
				t.Errorf("%s.%s: %s\n%s\n%s", c.pkg, c.name, why, c.f.text, prog)
			}
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d functions differ", mismatches, len(cases))
	}
	leanEscapeUnexpected(t, sink, cases)
	leanEscapeFloors(t, cases, skipped)
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// leanEscapeDiffers says how the analyzer and the model differ on a function,
// or what the design says that neither of them does.
func leanEscapeDiffers(c *leanEscapeCase) string {
	for slot := range c.model {
		if _, ok := c.stores[slot]; !ok {
			return fmt.Sprintf("the Lean model reports slot %v, which is no store into r", slot)
		}
	}
	for _, slot := range slices.SortedFunc(maps.Keys(c.stores), leanEscapeSlotLess) {
		if c.model[slot] != c.goReported[slot] {
			return fmt.Sprintf("the store at slot %v: the analyzer reports result-zero %v, the Lean model %v (wf %v)",
				slot, c.goReported[slot], c.model[slot], c.wf)
		}
	}
	if c.wf != c.f.wf {
		return fmt.Sprintf("the Lean model says wf %v, the generator expects %v", c.wf, c.f.wf)
	}
	if c.f.first != nil {
		slot := leanEscapeFirstStore(c)
		if c.goReported[slot] != *c.f.first {
			return fmt.Sprintf("the design says the first store, slot %v, is reported: %v; the analyzer says %v",
				slot, *c.f.first, c.goReported[slot])
		}
	}

	return ""
}

func leanEscapeSlotLess(a, b [2]int) int {
	if a[0] != b[0] {
		return a[0] - b[0]
	}

	return a[1] - b[1]
}

// leanEscapeFirstStore is the slot of the store that comes first in the source.
func leanEscapeFirstStore(c *leanEscapeCase) [2]int {
	var first [2]int
	pos := token.NoPos
	for slot, p := range c.stores {
		if pos == token.NoPos || p < pos {
			first, pos = slot, p
		}
	}

	return first
}

// leanEscapeSetup copies the stub of samber/mo into the GOPATH dir.
func leanEscapeSetup(t *testing.T, dir string) {
	t.Helper()
	to := filepath.Join(dir, "src", "github.com", "samber", "mo")
	if err := os.MkdirAll(to, 0o755); err != nil {
		t.Fatal(err)
	}
	entries, err := os.ReadDir(leanEscapeMo)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		b, err := os.ReadFile(filepath.Join(leanEscapeMo, e.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(to, e.Name()), b, 0o644); err != nil {
			t.Fatal(err)
		}
	}
}

// leanEscapeWriteSources writes the generated packages under dir, a GOPATH, and
// returns each function by "package.function", and the import paths.
func leanEscapeWriteSources(t *testing.T, dir string, pkgs [][]leanEscapeFunc) (map[string]leanEscapeFunc, []string) {
	t.Helper()
	funcs := make(map[string]leanEscapeFunc)
	var paths []string
	for i, fs := range pkgs {
		name := fmt.Sprintf("rze%02d", i)
		var sb strings.Builder
		fmt.Fprintf(&sb, leanEscapeHeader, name)
		for _, f := range fs {
			sb.WriteString(f.text)
			sb.WriteByte('\n')
			funcs[name+"."+f.name] = f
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

	return funcs, paths
}

// leanEscapeCollect lists the functions the model can read, in a fixed order,
// and counts the others by reason. It fails the test when a function went
// missing, or the SSA broke what the model assumes.
func leanEscapeCollect(t *testing.T, sink *leanEscapeSink, funcs map[string]leanEscapeFunc, paths []string) ([]*leanEscapeCase, map[string]int) {
	t.Helper()
	var cases []*leanEscapeCase
	skipped := make(map[string]int)
	seen := make(map[string]bool)
	for _, path := range paths {
		pkg := sink.packages[path]
		if pkg == nil {
			t.Fatalf("the probe did not run on %s", path)
		}
		for _, r := range pkg.fns {
			key := path + "." + r.name
			seen[key] = true
			switch {
			case r.bad != "":
				t.Errorf("%s: %s", key, r.bad)
			case r.prog == nil:
				skipped[r.skip]++
				if f := funcs[key]; f.family == "kind" || f.family == "shape" {
					t.Errorf("%s (%s) is outside the model: %s\n%s", key, f.family, r.skip, f.text)
				}
			default:
				cases = append(cases, &leanEscapeCase{leanEscapeRead: r, f: funcs[key]})
			}
		}
	}
	for key := range funcs {
		if !seen[key] {
			t.Fatalf("the probe read no function %s", key)
		}
	}
	slices.SortFunc(cases, func(a, b *leanEscapeCase) int {
		return strings.Compare(a.pkg+"."+a.name, b.pkg+"."+b.name)
	})

	return cases, skipped
}

// leanEscapeUnexpected fails the test for a result-zero report inside a compared
// function that is not at a store into r, when the address has escaped. The
// rule reports where a zero is returned or passed only while r is followed,
// so after an escape such a report is a use the model does not cover.
func leanEscapeUnexpected(t *testing.T, sink *leanEscapeSink, cases []*leanEscapeCase) {
	t.Helper()
	n := 0
	for _, c := range cases {
		if !c.escapes {
			continue
		}
		stores := make(map[token.Pos]bool)
		for _, p := range c.stores {
			stores[p] = true
		}
		for pos := range sink.packages[c.pkg].reported {
			if pos >= c.lo && pos < c.hi && !stores[pos] {
				n++
				if n <= 5 {
					t.Errorf("%s.%s: result-zero reports at %v, which is no store into r\n%s", c.pkg, c.name, pos, c.f.text)
				}
			}
		}
	}
	if n > 0 {
		t.Errorf("%d reports outside the stores into r", n)
	}
}
