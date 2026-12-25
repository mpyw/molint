// Property tests on generated functions, for what no Lean theorem and no
// differential test covers: the memo of the tracer, the reader of branch
// conditions, the rules that share the tracer, and changes to a function that
// must not change a report.
//
//declscope:namespace property
package internal

import (
	"fmt"
	"go/ast"
	"go/importer"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"math/rand/v2"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
	"pgregory.net/rapid"

	"github.com/mpyw/molint/internal/flow"
	"github.com/mpyw/molint/internal/nilcheck"
	"github.com/mpyw/molint/internal/rule"
)

const (
	// propertyVars is how many pointer variables a function declares.
	propertyVars = 4
	propertyMo   = "github.com/samber/mo"
)

// propertyStmt is one statement of a generated function. Kept as a tree, a
// function can be written in several ways that mean the same.
type propertyStmt struct {
	// kind is assign, judge, return, if or for.
	kind string
	// x is the variable assigned, judged, returned or compared with nil. A
	// branch with no x tests a call.
	x int
	// value is what an assignment stores: nil, new, call, or the variable
	// from.
	value string
	from  int
	// eq says a comparison is x == nil, not x != nil.
	eq         bool
	then, els_ []*propertyStmt
}

// propertyFunc is a generated function. When inMemory is set, a deferred
// literal loads every variable, so that SSA keeps them in memory.
type propertyFunc struct {
	body     []*propertyStmt
	inMemory bool
}

// last is the judged point right before the return, on the value returned.
func (f *propertyFunc) last() *propertyStmt { return f.body[len(f.body)-1] }

type propertyGen struct {
	t      *rapid.T
	judges int
}

func (g *propertyGen) pick(n int) int { return rapid.IntRange(0, n-1).Draw(g.t, "pick") }

func (g *propertyGen) block(depth int) []*propertyStmt {
	var out []*propertyStmt
	for range 1 + g.pick(4) {
		out = append(out, g.stmt(depth))
	}
	return out
}

func (g *propertyGen) stmt(depth int) *propertyStmt {
	k := g.pick(12)
	if depth > 3 {
		k %= 6
	}
	s := &propertyStmt{x: g.pick(propertyVars)}
	switch {
	case k < 4:
		s.kind = "assign"
		s.value = []string{"nil", "new", "call", "var", "var"}[g.pick(5)]
		s.from = g.pick(propertyVars)
	case k < 6:
		s.kind = "judge"
		g.judges++
	default:
		s.kind = []string{"if", "if", "for"}[g.pick(3)]
		if g.pick(3) == 0 {
			s.x = -1
		}
		s.eq = g.pick(2) == 0
		s.then = g.block(depth + 1)
		if s.kind == "if" && g.pick(2) == 0 {
			s.els_ = g.block(depth + 1)
		}
	}
	return s
}

func propertyDraw(t *rapid.T) *propertyFunc {
	g := &propertyGen{t: t}
	f := &propertyFunc{inMemory: g.pick(2) == 0}
	for range 3 {
		f.body = append(f.body, g.block(0)...)
	}
	f.body = append(f.body, &propertyStmt{kind: "judge", x: g.pick(propertyVars)})
	return f
}

// propertyStyle is how a function is written. The zero value is the plain
// way, and each field is a change that must not change a report.
type propertyStyle struct {
	// yoda writes nil == x for x == nil.
	yoda bool
	// swap writes an if with the comparison negated and the arms exchanged.
	swap bool
	// dead puts statements after the last return.
	dead bool
	// names are the names of the variables.
	names string
}

// propertyWriter writes a function, and notes the line of each judged point.
type propertyWriter struct {
	style propertyStyle
	lines []string
	// judges is the lines of the judged points, in the order of the tree.
	judges map[*propertyStmt]int
}

func (w *propertyWriter) line(format string, args ...any) {
	w.lines = append(w.lines, fmt.Sprintf(format, args...))
}

func (w *propertyWriter) name(v int) string { return fmt.Sprintf("%s%d", w.style.names, v) }

func (w *propertyWriter) cond(s *propertyStmt, eq bool) string {
	op := "!="
	if eq {
		op = "=="
	}
	switch {
	case s.x < 0 && eq == s.eq:
		return "cond()"
	case s.x < 0:
		return "!cond()"
	case w.style.yoda:
		return "nil " + op + " " + w.name(s.x)
	default:
		return w.name(s.x) + " " + op + " nil"
	}
}

func (w *propertyWriter) block(list []*propertyStmt) {
	for _, s := range list {
		w.stmt(s)
	}
}

func (w *propertyWriter) stmt(s *propertyStmt) {
	switch s.kind {
	case "assign":
		value := map[string]string{"nil": "nil", "new": "&T{}", "call": "get()", "var": w.name(s.from)}[s.value]
		w.line("%s = %s", w.name(s.x), value)
	case "judge":
		// The rules that share the tracer judge one value at one point,
		// each on a line of its own.
		w.judges[s] = len(w.lines)
		w.line("_ = mo.Some(%s)", w.name(s.x))
		w.line("h.P = %s", w.name(s.x))
		w.line("_ = o.OrElse(%s)", w.name(s.x))
	case "if":
		then, els_, eq := s.then, s.els_, s.eq
		if w.style.swap {
			then, els_, eq = els_, then, !eq
		}
		w.line("if %s {", w.cond(s, eq))
		w.block(then)
		w.line("} else {")
		w.block(els_)
		w.line("}")
	case "for":
		w.line("for %s {", w.cond(s, s.eq))
		w.block(s.then)
		w.line("}")
	}
}

func (w *propertyWriter) function(name string, f *propertyFunc) {
	w.line("func %s(o mo.Option[*T], h *H) *T {", name)
	names := make([]string, propertyVars)
	for i := range names {
		names[i] = w.name(i)
	}
	w.line("var %s *T", strings.Join(names, ", "))
	if f.inMemory {
		w.line("defer func() { use(%s) }()", strings.Join(names, ", "))
	}
	w.line("use(%s)", strings.Join(names, ", "))
	w.block(f.body)
	w.line("return %s", w.name(f.last().x))
	if w.style.dead {
		w.line("%s = nil", names[0])
		w.line("h.P = %s", names[0])
		w.line("return %s", names[0])
	}
	w.line("}")
}

const propertyHeader = `package p

import "github.com/samber/mo"

type T struct{}
type H struct{ P *T }

func get() *T { return &T{} }
func cond() bool { return false }
func use(...*T) {}`

// propertyImporter gives the stub of samber/mo that the fixtures use.
type propertyImporter struct{ mo *types.Package }

func (i propertyImporter) Import(path string) (*types.Package, error) {
	if path != propertyMo {
		return nil, fmt.Errorf("unexpected import %q", path)
	}
	return i.mo, nil
}

func newPropertyImporter(t *testing.T) propertyImporter {
	t.Helper()
	dir := filepath.Join("..", "testdata", "src", filepath.FromSlash(propertyMo))
	entries, err := os.ReadDir(dir)
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	var files []*ast.File
	for _, e := range entries {
		f, err := parser.ParseFile(fset, filepath.Join(dir, e.Name()), nil, 0)
		if err != nil {
			t.Fatal(err)
		}
		files = append(files, f)
	}
	conf := types.Config{Importer: importer.Default()}
	pkg, err := conf.Check(propertyMo, fset, files, nil)
	if err != nil {
		t.Fatal(err)
	}
	return propertyImporter{mo: pkg}
}

// propertyBuild gives the SSA form of a package, and a pass on it.
func propertyBuild(t *rapid.T, imp types.Importer, src string) (*ssa.Package, *analysis.Pass) {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "p.go", src, parser.ParseComments)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	files := []*ast.File{file}
	pkg, info, err := ssautil.BuildPackage(&types.Config{Importer: imp}, fset, types.NewPackage("p", "p"), files, 0)
	if err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	built := &buildssa.SSA{Pkg: pkg}
	var add func(fn *ssa.Function)
	add = func(fn *ssa.Function) {
		built.SrcFuncs = append(built.SrcFuncs, fn)
		for _, anon := range fn.AnonFuncs {
			add(anon)
		}
	}
	for _, d := range file.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok {
			add(pkg.Func(fd.Name.Name))
		}
	}
	return pkg, &analysis.Pass{
		Fset: fset, Files: files, Pkg: pkg.Pkg, TypesInfo: info,
		ReadFile: func(string) ([]byte, error) { return []byte(src), nil },
		ResultOf: map[*analysis.Analyzer]any{buildssa.Analyzer: built},
	}
}

// propertyPackage writes functions F0, F1, … in the order of order, builds
// them, and gives the writer that knows the judged points.
func propertyPackage(t *rapid.T, imp types.Importer, funcs []*propertyFunc, order []int, style propertyStyle) (*propertyWriter, *ssa.Package, *analysis.Pass, string) {
	w := &propertyWriter{style: style, judges: make(map[*propertyStmt]int)}
	w.lines = strings.Split(propertyHeader, "\n")
	for _, i := range order {
		w.function(fmt.Sprintf("F%d", i), funcs[i])
	}
	src := strings.Join(w.lines, "\n") + "\n"
	pkg, pass := propertyBuild(t, imp, src)
	return w, pkg, pass, src
}

// propertyReports runs molint, and gives the rules reported on each line,
// counted from 0.
func propertyReports(t *rapid.T, pass *analysis.Pass, src string) map[int][]string {
	out := make(map[int][]string)
	pass.Report = func(d analysis.Diagnostic) {
		i := strings.LastIndex(d.Message, "[")
		line := pass.Fset.Position(d.Pos).Line - 1
		out[line] = append(out[line], strings.Trim(d.Message[i:], "[]"))
	}
	if _, err := Run(pass, Config{On: rule.OnByDefault}); err != nil {
		t.Fatalf("%v\n%s", err, src)
	}
	return out
}

// propertyQuery is a value judged at a point.
type propertyQuery struct {
	v  ssa.Value
	at flow.Site
}

// propertyQueries lists what the rules judge in fn: what it returns, and the
// pointers it gives to a call or stores.
func propertyQueries(fn *ssa.Function) []propertyQuery {
	var out []propertyQuery
	for _, r := range flow.Returns(fn) {
		out = append(out, propertyQuery{r.Values[0], r.Site})
	}
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			switch in := in.(type) {
			case *ssa.Call:
				for _, a := range in.Call.Args {
					out = append(out, propertyQuery{a, flow.SiteAt(b)})
				}
			case *ssa.Store:
				out = append(out, propertyQuery{in.Val, flow.SiteAt(b)})
			}
		}
	}
	return out
}

// TestPropertyTracerMemo asks one tracer about the values of a function in a
// drawn order, twice over, and holds each answer to that of a tracer that was
// asked nothing before. That every question gets an answer also shows that
// the tracer ends, on φ-nodes in loops and on loads stored back in loops.
func TestPropertyTracerMemo(t *testing.T) {
	imp := newPropertyImporter(t)
	bad, good, memory := 0, 0, 0
	rapid.Check(t, func(t *rapid.T) {
		f := propertyDraw(t)
		_, pkg, _, src := propertyPackage(t, imp, []*propertyFunc{f}, []int{0}, propertyStyle{names: "v"})
		qs := propertyQueries(pkg.Func("F0"))
		want := make([]bool, len(qs))
		for i, q := range qs {
			want[i] = flow.NilTracer().Is(q.v, q.at)
			if want[i] {
				bad++
			} else {
				good++
			}
		}
		if f.inMemory {
			memory++
		}
		seed := rapid.Uint64().Draw(t, "order")
		rng := rand.New(rand.NewPCG(seed, 0))
		shared := flow.NilTracer()
		for range 2 {
			for _, i := range rng.Perm(len(qs)) {
				if got := shared.Is(qs[i].v, qs[i].at); got != want[i] {
					t.Fatalf("%s = %s is %v for a tracer asked before, and %v for a new one\n%s", qs[i].v.Name(), qs[i].v, got, want[i], src)
				}
			}
		}
	})
	t.Logf("%d values judged nil, %d not, %d functions with variables in memory", bad, good, memory)
	if bad < 100 || good < 100 || memory < 10 {
		t.Errorf("the generator makes too few of a kind: %d nil, %d not, %d in memory", bad, good, memory)
	}
}

// propertyEdge is one edge that leaves a block by an if.
type propertyEdge struct{ from, to *ssa.BasicBlock }

// propertyBranches reads each if of fn as a run would: it puts nil in place
// of v, takes the side the comparison gives, and knows that a run on that
// side has v nil. It gives what each edge says of v.
func propertyBranches(fn *ssa.Function, v ssa.Value) map[propertyEdge]nilcheck.State {
	out := make(map[propertyEdge]nilcheck.State)
	isNil := func(x ssa.Value) bool {
		c, ok := x.(*ssa.Const)
		return ok && c.IsNil()
	}
	for _, b := range fn.Blocks {
		br, ok := b.Instrs[len(b.Instrs)-1].(*ssa.If)
		if !ok || b.Succs[0] == b.Succs[1] {
			continue
		}
		cmp, ok := br.Cond.(*ssa.BinOp)
		if !ok {
			continue
		}
		if onLeft, onRight := cmp.X == v && isNil(cmp.Y), cmp.Y == v && isNil(cmp.X); !onLeft && !onRight {
			continue
		}
		whenNil, whenNot := b.Succs[1], b.Succs[0]
		if cmp.Op == token.EQL {
			whenNil, whenNot = whenNot, whenNil
		}
		out[propertyEdge{b, whenNil}] = nilcheck.Nil
		out[propertyEdge{b, whenNot}] = nilcheck.NonNil
	}
	return out
}

// propertyReachesWithout reports whether the entry of fn reaches to when no
// path takes cut.
func propertyReachesWithout(fn *ssa.Function, cut propertyEdge, to *ssa.BasicBlock) bool {
	seen := map[*ssa.BasicBlock]bool{fn.Blocks[0]: true}
	queue := []*ssa.BasicBlock{fn.Blocks[0]}
	for len(queue) > 0 {
		b := queue[0]
		queue = queue[1:]
		for _, s := range b.Succs {
			if !seen[s] && (propertyEdge{b, s}) != cut {
				seen[s] = true
				queue = append(queue, s)
			}
		}
	}
	return seen[to]
}

// propertyPointers are the values of fn that a branch may compare with nil.
func propertyPointers(fn *ssa.Function) []ssa.Value {
	var out []ssa.Value
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if v, ok := in.(ssa.Value); ok {
				if p, ok := v.Type().(*types.Pointer); ok && types.Identical(p.Elem(), fn.Pkg.Pkg.Scope().Lookup("T").Type()) {
					out = append(out, v)
				}
			}
		}
	}
	return out
}

// TestPropertyBranchesReadAsPaths holds nilcheck.At and nilcheck.OnEdge to a
// second reader. At says something exactly when every path to the block takes
// one edge of an if that says it, and it says what such an edge says.
func TestPropertyBranchesReadAsPaths(t *testing.T) {
	imp := newPropertyImporter(t)
	count := make(map[nilcheck.State]int)
	rapid.Check(t, func(t *rapid.T) {
		_, pkg, _, src := propertyPackage(t, imp, []*propertyFunc{propertyDraw(t)}, []int{0}, propertyStyle{names: "v"})
		fn := pkg.Func("F0")
		for _, v := range propertyPointers(fn) {
			edges := propertyBranches(fn, v)
			for _, b := range fn.Blocks {
				// The block a recovered panic returns from.
				if b == fn.Recover {
					continue
				}
				want := make(map[nilcheck.State]bool)
				for e, st := range edges {
					if !propertyReachesWithout(fn, e, b) {
						want[st] = true
					}
				}
				if len(want) == 0 {
					want[nilcheck.Unknown] = true
				}
				got := nilcheck.At(v, b)
				if !want[got] {
					t.Fatalf("At(%s, block %d) is %v, and the paths say %v\n%s", v.Name(), b.Index, got, slices.Collect(maps.Keys(want)), src)
				}
				count[got]++
				for _, s := range b.Succs {
					want, says := edges[propertyEdge{b, s}]
					if !says {
						want = got
					}
					if on := nilcheck.OnEdge(v, b, s); on != want {
						t.Fatalf("OnEdge(%s, %d, %d) is %v, want %v\n%s", v.Name(), b.Index, s.Index, on, want, src)
					}
				}
			}
		}
	})
	t.Logf("%d answers unknown, %d nil, %d not nil", count[nilcheck.Unknown], count[nilcheck.Nil], count[nilcheck.NonNil])
	for _, st := range []nilcheck.State{nilcheck.Unknown, nilcheck.Nil, nilcheck.NonNil} {
		if count[st] < 100 {
			t.Errorf("only %d answers are %v", count[st], st)
		}
	}
}

// propertyRun runs a function on drawn branches. A value is true when it is
// nil. A cell of memory is the pointer that a store left in it.
type propertyRun struct {
	t     *rapid.T
	vals  map[ssa.Value]bool
	mem   map[*ssa.Alloc]bool
	known int
}

func (r *propertyRun) value(v ssa.Value) bool {
	if c, ok := v.(*ssa.Const); ok {
		return c.IsNil()
	}
	return r.vals[v]
}

// step runs one instruction that is no φ-node and leaves no block.
func (r *propertyRun) step(in ssa.Instruction) {
	switch in := in.(type) {
	case *ssa.Alloc:
		r.vals[in] = false
		r.mem[in] = true
	case *ssa.Store:
		if a, ok := in.Addr.(*ssa.Alloc); ok {
			r.mem[a] = r.value(in.Val)
		}
	case *ssa.UnOp:
		if a, ok := in.X.(*ssa.Alloc); ok && in.Op == token.MUL {
			r.vals[in] = r.mem[a]
		}
	case *ssa.Call:
		r.vals[in] = rapid.Bool().Draw(r.t, "call")
	}
}

// next is the block a run goes on to, or nil when it returns.
func (r *propertyRun) next(b *ssa.BasicBlock) *ssa.BasicBlock {
	switch last := b.Instrs[len(b.Instrs)-1].(type) {
	case *ssa.Jump:
		return b.Succs[0]
	case *ssa.If:
		taken := r.vals[last.Cond]
		if cmp, ok := last.Cond.(*ssa.BinOp); ok {
			taken = (r.value(cmp.X) == r.value(cmp.Y)) == (cmp.Op == token.EQL)
		}
		if taken {
			return b.Succs[0]
		}
		return b.Succs[1]
	}
	return nil
}

// TestPropertyBranchesHoldOnRuns runs generated functions, and holds what
// nilcheck says of each value on the way to what the value is there.
func TestPropertyBranchesHoldOnRuns(t *testing.T) {
	imp := newPropertyImporter(t)
	known := 0
	rapid.Check(t, func(t *rapid.T) {
		_, pkg, _, src := propertyPackage(t, imp, []*propertyFunc{propertyDraw(t)}, []int{0}, propertyStyle{names: "v"})
		fn := pkg.Func("F0")
		pointers := propertyPointers(fn)
		r := &propertyRun{t: t, vals: make(map[ssa.Value]bool), mem: make(map[*ssa.Alloc]bool)}
		check := func(what string, st nilcheck.State, v ssa.Value) {
			if st == nilcheck.Unknown {
				return
			}
			r.known++
			if (st == nilcheck.Nil) != r.vals[v] {
				t.Fatalf("%s says %s is nil: %v, and in a run it is: %v\n%s", what, v.Name(), st == nilcheck.Nil, r.vals[v], src)
			}
		}
		b := fn.Blocks[0]
		for range 60 {
			for _, in := range b.Instrs {
				if _, ok := in.(*ssa.Phi); !ok {
					r.step(in)
				}
			}
			to := r.next(b)
			if to == nil {
				break
			}
			for _, v := range pointers {
				if v.(ssa.Instruction).Block().Dominates(b) {
					check(fmt.Sprintf("OnEdge(%d, %d)", b.Index, to.Index), nilcheck.OnEdge(v, b, to), v)
				}
			}
			// The φ-nodes of a block take their edges all at once.
			phis := make(map[ssa.Value]bool)
			for _, in := range to.Instrs {
				if phi, ok := in.(*ssa.Phi); ok {
					phis[phi] = r.value(phi.Edges[slices.Index(to.Preds, b)])
				}
			}
			maps.Copy(r.vals, phis)
			for _, v := range pointers {
				if def := v.(ssa.Instruction).Block(); def != to && def.Dominates(to) {
					check(fmt.Sprintf("At(%d)", to.Index), nilcheck.At(v, to), v)
				}
			}
			b = to
		}
		known += r.known
	})
	t.Logf("%d answers held to a run", known)
	if known < 100 {
		t.Errorf("only %d answers were held to a run", known)
	}
}

// TestPropertyRulesShareTheTracer holds wrap-nil, field-nil-store and
// unwrap-nil to one verdict on one value at one point, and return-nil to the
// same on the value returned right after. Each rule asks the tracer on its
// own, about its own operand.
func TestPropertyRulesShareTheTracer(t *testing.T) {
	imp := newPropertyImporter(t)
	bad, good := 0, 0
	rapid.Check(t, func(t *rapid.T) {
		f := propertyDraw(t)
		w, _, pass, src := propertyPackage(t, imp, []*propertyFunc{f}, []int{0}, propertyStyle{names: "v"})
		reports := propertyReports(t, pass, src)
		for s, line := range w.judges {
			names := []rule.Name{rule.WrapNil, rule.FieldNilStore, rule.UnwrapNil}
			if s == f.last() {
				names = append(names, rule.ReturnNil)
			}
			first := slices.Contains(reports[line], string(names[0]))
			if first {
				bad++
			} else {
				good++
			}
			for i, name := range names {
				if got := slices.Contains(reports[line+i], string(name)); got != first {
					t.Fatalf("%s reports line %d: %v, and %s reports line %d: %v\n%s", names[0], line+1, first, name, line+i+1, got, src)
				}
			}
		}
	})
	t.Logf("%d points reported, %d not", bad, good)
	if bad < 50 || good < 50 {
		t.Errorf("too few points of a kind: %d reported, %d not", bad, good)
	}
}

// TestPropertyReportsSurviveRewrites writes the same functions in other ways,
// and holds the reports of each judged point to those of the plain way.
//
// A call between two statements is no such way. After if x == nil {…}, a
// φ-node reads x on each edge that joins there, and a call at the join takes
// the edges away from it.
func TestPropertyReportsSurviveRewrites(t *testing.T) {
	imp := newPropertyImporter(t)
	styles := map[string]propertyStyle{
		"nil on the left":                      {names: "v", yoda: true},
		"each condition negated, arms swapped": {names: "v", swap: true},
		"code after the last return":           {names: "v", dead: true},
		"other names":                          {names: "renamed"},
	}
	reported := 0
	rapid.Check(t, func(t *rapid.T) {
		funcs := []*propertyFunc{propertyDraw(t), propertyDraw(t)}
		verdicts := func(order []int, style propertyStyle) (map[*propertyStmt][]string, string) {
			w, _, pass, src := propertyPackage(t, imp, funcs, order, style)
			reports := propertyReports(t, pass, src)
			out := make(map[*propertyStmt][]string)
			total := 0
			for s, line := range w.judges {
				span := 3
				if s == funcs[0].last() || s == funcs[1].last() {
					span++ // the return after it
				}
				for i := range span {
					out[s] = append(out[s], reports[line+i]...)
				}
				total += len(out[s])
			}
			// A report on any other line, such as in the dead code, is
			// in no list, and shows as a difference in the total.
			for _, names := range reports {
				total -= len(names)
			}
			if total != 0 {
				t.Fatalf("%d reports are on no judged point\n%s", -total, src)
			}
			return out, src
		}
		want, plain := verdicts([]int{0, 1}, propertyStyle{names: "v"})
		for _, names := range want {
			reported += len(names)
		}
		hold := func(what string, got map[*propertyStmt][]string, src string) {
			for s, names := range want {
				if !slices.Equal(got[s], names) {
					t.Fatalf("%s: a point has the reports %v, and in the plain way %v\n%s\n\nplain:\n%s", what, got[s], names, src, plain)
				}
			}
		}
		for _, what := range slices.Sorted(maps.Keys(styles)) {
			got, src := verdicts([]int{0, 1}, styles[what])
			hold(what, got, src)
		}
		got, src := verdicts([]int{1, 0}, propertyStyle{names: "v"})
		hold("the functions in the other order", got, src)
	})
	t.Logf("%d reports held", reported)
	if reported < 100 {
		t.Errorf("only %d reports were held", reported)
	}
}
