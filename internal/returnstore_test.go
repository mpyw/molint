// The return store: a return with operands is judged on the value it stores,
// whatever a deferred literal does to the result variable afterwards. The test
// generates every function of the shape `defer ...; return V`, reads the
// program back from the real SSA of each, and holds the analyzer to the rule.
//
//declscope:namespace returnStore
package internal

import (
	"fmt"
	"go/token"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/rule"
)

// returnStoreHeader is what the generated package declares. The one placeholder
// is the package name.
const returnStoreHeader = `package %s

type T struct{}

func f() *T { return &T{} }

func sink(*T) {}

`

// returnStoreOperands and returnStoreEffects name the stored operands and the deferred
// literals the generator mixes. The source of each is the statement that
// stores, or the one that only loads the variable.
var (
	returnStoreOperands = map[string]string{"nil": "nil", "lit": "&T{}", "out": "f()"}
	returnStoreEffects  = map[string]string{
		"keeps":   "sink(p)",
		"setsNil": "p = nil",
		"setsLit": "p = &T{}",
		"setsOut": "p = f()",
	}
)

// returnStoreMaxDefers is how many deferred literals a function has at most.
const returnStoreMaxDefers = 3

// returnStoreProg is one function: what the return stores, and what the deferred
// literals do.
type returnStoreProg struct {
	stored string
	// Deferred lists the literals in the order they run.
	deferred []string
}

// reports is the rule: the return is judged on the value it stores.
func (p *returnStoreProg) reports() bool { return p.stored == "nil" }

// last is what the caller gets: what the return stores, or what the last
// literal that writes the variable leaves there. It is nil, lit or out.
func (p *returnStoreProg) last() string {
	v := p.stored
	for _, e := range p.deferred {
		if w, ok := map[string]string{"setsNil": "nil", "setsLit": "lit", "setsOut": "out"}[e]; ok {
			v = w
		}
	}

	return v
}

// returnStoreReturn is one function the probe read: its program, or why it is
// outside the shape.
type returnStoreReturn struct {
	name string
	pos  token.Pos
	prog *returnStoreProg
	skip string
}

// returnStoreProbe runs molint on its own pass, with the return-nil reports
// captured, and reads each generated function from the same SSA.
func returnStoreProbe(returns *[]returnStoreReturn, reported map[token.Pos]bool) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "returnstoreprobe",
		Doc:      "reads generated functions back from SSA, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			molint := *pass
			molint.Report = func(d analysis.Diagnostic) {
				if strings.HasSuffix(d.Message, " ["+string(rule.ReturnNil)+"]") {
					reported[d.Pos] = true
				}
			}
			if _, err := Run(&molint, Config{On: rule.OnByDefault}); err != nil {
				return nil, err
			}
			for _, fn := range info.SrcFuncs {
				if strings.HasPrefix(fn.Name(), "RS") && fn.Parent() == nil {
					*returns = append(*returns, returnStoreRead(fn))
				}
			}

			return nil, nil
		},
	}
}

// returnStoreRead reads the one return of fn.
func returnStoreRead(fn *ssa.Function) returnStoreReturn {
	r := returnStoreReturn{name: fn.Name()}
	var rets []*ssa.Return
	for _, b := range fn.Blocks {
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok && ret.Pos().IsValid() {
			rets = append(rets, ret)
		}
	}
	if len(rets) != 1 {
		r.skip = fmt.Sprintf("%d returns with a position", len(rets))

		return r
	}
	ret := rets[0]
	r.pos = ret.Pos()
	prog, skip := returnStoreProgOf(fn, ret)
	r.prog, r.skip = prog, skip

	return r
}

func returnStoreProgOf(fn *ssa.Function, ret *ssa.Return) (*returnStoreProg, string) {
	var defers []*ssa.Defer
	for _, b := range fn.Blocks {
		for _, in := range b.Instrs {
			if d, ok := in.(*ssa.Defer); ok {
				defers = append(defers, d)
			}
		}
	}
	stored := ret.Results[0]
	var variable ssa.Value
	if len(defers) > 0 {
		load, ok := stored.(*ssa.UnOp)
		if !ok {
			return nil, "a deferred function and a result that is not loaded"
		}
		variable = load.X
		stored = nil
		for _, in := range ret.Block().Instrs {
			if st, ok := in.(*ssa.Store); ok && st.Addr == variable && st.Pos() == ret.Pos() {
				stored = st.Val
			}
		}
		if stored == nil {
			return nil, "the return stores nothing into its result"
		}
	}
	op, skip := returnStoreOperand(stored)
	if skip != "" {
		return nil, skip
	}
	prog := &returnStoreProg{stored: op, deferred: []string{}}
	// The deferred literals run last first.
	for _, d := range slices.Backward(defers) {
		eff, skip := returnStoreEffect(d, variable)
		if skip != "" {
			return nil, skip
		}
		prog.deferred = append(prog.deferred, eff)
	}

	return prog, ""
}

func returnStoreOperand(v ssa.Value) (string, string) {
	switch v := v.(type) {
	case *ssa.Const:
		if v.IsNil() {
			return "nil", ""
		}
	case *ssa.Alloc:
		return "lit", ""
	case *ssa.Call:
		return "out", ""
	}

	return "", fmt.Sprintf("a stored value of kind %T", v)
}

// returnStoreEffect reads one deferred literal: what it stores into the captured
// result variable, or that it only loads it.
func returnStoreEffect(d *ssa.Defer, variable ssa.Value) (string, string) {
	mc, ok := d.Call.Value.(*ssa.MakeClosure)
	if !ok {
		return "", "a deferred call that is not a literal"
	}
	lit := mc.Fn.(*ssa.Function)
	bound := slices.Index(mc.Bindings, variable)
	if bound < 0 {
		return "", "a deferred literal that does not capture the result"
	}
	var stores []*ssa.Store
	for _, b := range lit.Blocks {
		for _, in := range b.Instrs {
			if st, ok := in.(*ssa.Store); ok && st.Addr == lit.FreeVars[bound] {
				stores = append(stores, st)
			}
		}
	}
	switch len(stores) {
	case 0:
		return "keeps", ""
	case 1:
		op, skip := returnStoreOperand(stores[0].Val)
		if skip != "" {
			return "", skip
		}

		return map[string]string{"nil": "setsNil", "lit": "setsLit", "out": "setsOut"}[op], ""
	}

	return "", "a deferred literal with several stores"
}

// returnStoreSources writes every function of the shape and returns its source by
// name. Each function is `RS<n>`.
func returnStoreSources(t *testing.T, dir string) (map[string]string, string) {
	t.Helper()
	const pkg = "rs"
	var sb strings.Builder
	fmt.Fprintf(&sb, returnStoreHeader, pkg)
	sources := make(map[string]string)
	effects := []string{"keeps", "setsNil", "setsLit", "setsOut"}
	stored := []string{"nil", "lit", "out"}
	// lists holds every sequence of at most returnStoreMaxDefers effects, in the
	// order the defer statements are written.
	lists := [][]string{nil}
	for n := 1; n <= returnStoreMaxDefers; n++ {
		for _, prefix := range slices.Clone(lists) {
			if len(prefix) != n-1 {
				continue
			}
			for _, e := range effects {
				lists = append(lists, append(slices.Clone(prefix), e))
			}
		}
	}
	n := 0
	for _, s := range stored {
		for _, list := range lists {
			name := fmt.Sprintf("RS%d", n)
			n++
			var body strings.Builder
			fmt.Fprintf(&body, "func %s() (p *T) {\n", name)
			for _, e := range list {
				fmt.Fprintf(&body, "\tdefer func() { %s }()\n", returnStoreEffects[e])
			}
			fmt.Fprintf(&body, "\treturn %s\n}\n\n", returnStoreOperands[s])
			sources[name] = body.String()
			sb.WriteString(body.String())
		}
	}
	pkgDir := filepath.Join(dir, "src", pkg)
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, pkg+".go"), []byte(sb.String()), 0o644); err != nil {
		t.Fatal(err)
	}

	return sources, pkg
}

// returnStoreCase is a function that was compared.
type returnStoreCase struct {
	returnStoreReturn
	analyzer bool
}

func TestReturnStoreJudgesTheStoredValue(t *testing.T) {
	dir := t.TempDir()
	sources, pkg := returnStoreSources(t, dir)
	var returns []returnStoreReturn
	reported := make(map[token.Pos]bool)
	analysistest.Run(t, dir, returnStoreProbe(&returns, reported), pkg)
	if t.Failed() {
		t.FailNow()
	}
	if len(returns) != len(sources) {
		t.Fatalf("the probe read %d of %d functions", len(returns), len(sources))
	}
	var cases []*returnStoreCase
	for _, r := range returns {
		if r.prog == nil {
			t.Errorf("%s: outside the shape: %s\n%s", r.name, r.skip, sources[r.name])
			continue
		}
		c := &returnStoreCase{returnStoreReturn: r, analyzer: reported[r.pos]}
		cases = append(cases, c)
		if c.analyzer != r.prog.reports() {
			t.Errorf("%s: the analyzer reports return-nil: %v, and the return stores %s\n%s",
				r.name, c.analyzer, r.prog.stored, sources[r.name])
		}
	}
	returnStoreFloors(t, cases)
}

// returnStoreFloors fails the test when a shape that must be generated is not.
func returnStoreFloors(t *testing.T, cases []*returnStoreCase) {
	t.Helper()
	// Every function of the shape: 3 stored operands, and 1 + 4 + 16 + 64 lists.
	if want := 3 * (1 + 4 + 16 + 64); len(cases) != want {
		t.Errorf("compared %d functions, want %d", len(cases), want)
	}
	count := func(ok func(c *returnStoreCase) bool) int {
		n := 0
		for _, c := range cases {
			if ok(c) {
				n++
			}
		}

		return n
	}
	floors := []struct {
		name  string
		floor int
		ok    func(c *returnStoreCase) bool
	}{
		{"reported, and the run returns the nil", 1, func(c *returnStoreCase) bool { return c.analyzer && c.prog.last() == "nil" }},
		{"reported, and the run returns no nil: a deferred literal overwrites it", 1, func(c *returnStoreCase) bool {
			return c.analyzer && c.prog.last() != "nil"
		}},
		{"not reported, and the run returns nil: a deferred literal stores nil", 1, func(c *returnStoreCase) bool {
			return !c.analyzer && c.prog.last() == "nil"
		}},
		{"not reported, and the run returns no nil", 1, func(c *returnStoreCase) bool { return !c.analyzer && c.prog.last() != "nil" }},
		{"no deferred literal", 3, func(c *returnStoreCase) bool { return len(c.prog.deferred) == 0 }},
		{"three deferred literals", 3, func(c *returnStoreCase) bool { return len(c.prog.deferred) == 3 }},
	}
	for _, e := range []string{"keeps", "setsNil", "setsLit", "setsOut"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *returnStoreCase) bool
		}{"a deferred literal " + e, 3, func(c *returnStoreCase) bool { return slices.Contains(c.prog.deferred, e) }})
	}
	for _, s := range []string{"nil", "lit", "out"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *returnStoreCase) bool
		}{"stores " + s, 3, func(c *returnStoreCase) bool { return c.prog.stored == s }})
	}
	for _, f := range floors {
		n := count(f.ok)
		t.Logf("%-70s %d", f.name, n)
		if n < f.floor {
			t.Errorf("%s: %d functions, want at least %d", f.name, n, f.floor)
		}
	}
}
