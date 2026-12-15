//go:build leanmodel

// The differential test of the return store: a return with operands is
// judged on the value it stores, whatever a deferred literal does to the
// result variable afterwards. It generates every function of the shape
// `defer ...; return V`, reads the real SSA of each into the Lean model of
// proof/Molint/ReturnStore, asks the model whether it reports the return,
// and holds the answer to what the analyzer reports there.
//
//declscope:namespace leanReturnStore
package internal

import (
	"encoding/json"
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

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/rule"
)

// leanReturnStoreHeader is what the generated package declares. The one placeholder
// is the package name.
const leanReturnStoreHeader = `package %s

type T struct{}

func f() *T { return &T{} }

func sink(*T) {}

`

// leanReturnStoreOperands and leanReturnStoreEffects name the stored operands and the deferred
// literals the generator mixes. The source of each is the statement that
// stores, or the one that only loads the variable.
var (
	leanReturnStoreOperands = map[string]string{"nil": "nil", "lit": "&T{}", "out": "f()"}
	leanReturnStoreEffects  = map[string]string{
		"keeps":   "sink(p)",
		"setsNil": "p = nil",
		"setsLit": "p = &T{}",
		"setsOut": "p = f()",
	}
)

// leanReturnStoreMaxDefers is how many deferred literals a function has at most.
const leanReturnStoreMaxDefers = 2

// leanReturnStoreProg is one function, as proof/Main.lean reads it.
type leanReturnStoreProg struct {
	Stored string `json:"stored"`
	// Deferred lists the literals in the order they run.
	Deferred []string `json:"deferred"`
}

// leanReturnStoreReturn is one function the probe read: its program, or why it is
// outside the model.
type leanReturnStoreReturn struct {
	name string
	pos  token.Pos
	prog *leanReturnStoreProg
	skip string
}

// leanReturnStoreProbe runs molint on its own pass, with the return-nil reports
// captured, and reads each generated function from the same SSA.
func leanReturnStoreProbe(returns *[]leanReturnStoreReturn, reported map[token.Pos]bool) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanrsprobe",
		Doc:      "reads generated functions into the Lean model, and runs molint on the same pass",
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
					*returns = append(*returns, leanReturnStoreRead(fn))
				}
			}

			return nil, nil
		},
	}
}

// leanReturnStoreRead reads the one return of fn into the model.
func leanReturnStoreRead(fn *ssa.Function) leanReturnStoreReturn {
	r := leanReturnStoreReturn{name: fn.Name()}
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
	prog, skip := leanReturnStoreProgOf(fn, ret)
	r.prog, r.skip = prog, skip

	return r
}

func leanReturnStoreProgOf(fn *ssa.Function, ret *ssa.Return) (*leanReturnStoreProg, string) {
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
	op, skip := leanReturnStoreOperand(stored)
	if skip != "" {
		return nil, skip
	}
	prog := &leanReturnStoreProg{Stored: op, Deferred: []string{}}
	// The deferred literals run last first.
	for _, d := range slices.Backward(defers) {
		eff, skip := leanReturnStoreEffect(d, variable)
		if skip != "" {
			return nil, skip
		}
		prog.Deferred = append(prog.Deferred, eff)
	}

	return prog, ""
}

func leanReturnStoreOperand(v ssa.Value) (string, string) {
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

// leanReturnStoreEffect reads one deferred literal: what it stores into the captured
// result variable, or that it only loads it.
func leanReturnStoreEffect(d *ssa.Defer, variable ssa.Value) (string, string) {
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
		op, skip := leanReturnStoreOperand(stores[0].Val)
		if skip != "" {
			return "", skip
		}

		return map[string]string{"nil": "setsNil", "lit": "setsLit", "out": "setsOut"}[op], ""
	}

	return "", "a deferred literal with several stores"
}

// leanReturnStoreSources writes every function of the shape and returns its source by
// name. Each function is `RS<n>`.
func leanReturnStoreSources(t *testing.T, dir string) (map[string]string, string) {
	t.Helper()
	const pkg = "rs"
	var sb strings.Builder
	fmt.Fprintf(&sb, leanReturnStoreHeader, pkg)
	sources := make(map[string]string)
	effects := []string{"keeps", "setsNil", "setsLit", "setsOut"}
	stored := []string{"nil", "lit", "out"}
	// lists holds every sequence of at most leanReturnStoreMaxDefers effects, in the
	// order the defer statements are written.
	lists := [][]string{nil}
	for n := 1; n <= leanReturnStoreMaxDefers; n++ {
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
				fmt.Fprintf(&body, "\tdefer func() { %s }()\n", leanReturnStoreEffects[e])
			}
			fmt.Fprintf(&body, "\treturn %s\n}\n\n", leanReturnStoreOperands[s])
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

type leanReturnStoreAnswer struct {
	Reports    bool `json:"reports"`
	ReturnsNil bool `json:"returnsNil"`
}

// leanReturnStoreCase is a function that was compared.
type leanReturnStoreCase struct {
	leanReturnStoreReturn
	reports, returnsNil, analyzer bool
}

func TestReturnStoreAgreesWithLean(t *testing.T) {
	dir := t.TempDir()
	sources, pkg := leanReturnStoreSources(t, dir)
	var returns []leanReturnStoreReturn
	reported := make(map[token.Pos]bool)
	analysistest.Run(t, dir, leanReturnStoreProbe(&returns, reported), pkg)
	if t.Failed() {
		t.FailNow()
	}
	if len(returns) != len(sources) {
		t.Fatalf("the probe read %d of %d functions", len(returns), len(sources))
	}
	var cases []*leanReturnStoreCase
	requests := []map[string]any{}
	for _, r := range returns {
		if r.prog == nil {
			t.Errorf("%s: outside the model: %s\n%s", r.name, r.skip, sources[r.name])
			continue
		}
		cases = append(cases, &leanReturnStoreCase{leanReturnStoreReturn: r, analyzer: reported[r.pos]})
		requests = append(requests, map[string]any{
			"fn": "returnstore", "stored": r.prog.Stored, "deferred": r.prog.Deferred,
		})
	}
	mismatches := 0
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanReturnStoreAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c := cases[i]
		c.reports, c.returnsNil = a.Reports, a.ReturnsNil
		if c.analyzer != c.reports {
			mismatches++
			if mismatches <= 5 {
				t.Errorf("%s: the analyzer reports return-nil %v, the Lean model %v\n%s",
					c.name, c.analyzer, c.reports, sources[c.name])
			}
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d functions differ", mismatches, len(cases))
	}
	leanReturnStoreAgreement(t, cases)
	leanReturnStoreFloors(t, cases)
}

// leanReturnStoreAgreement holds the model's own run to the theorem
// agree_iff_no_writes: grouped by the deferred literals, the verdict and the
// returned nil agree on every return exactly when no literal writes.
func leanReturnStoreAgreement(t *testing.T, cases []*leanReturnStoreCase) {
	t.Helper()
	agree := make(map[string]bool)
	for _, c := range cases {
		key := strings.Join(c.prog.Deferred, ",")
		if _, seen := agree[key]; !seen {
			agree[key] = true
		}
		if c.reports != c.returnsNil {
			agree[key] = false
		}
	}
	for key, all := range agree {
		writes := false
		for _, e := range strings.Split(key, ",") {
			writes = writes || (e != "" && e != "keeps")
		}
		if all == writes {
			t.Errorf("deferred [%s]: verdict and run agree on every return = %v, but a literal writes = %v", key, all, writes)
		}
	}
}

// leanReturnStoreFloors fails the test when a shape that must be generated is not.
func leanReturnStoreFloors(t *testing.T, cases []*leanReturnStoreCase) {
	t.Helper()
	// Every function of the shape: 3 stored operands, and 1 + 4 + 16 lists.
	if want := 3 * (1 + 4 + 16); len(cases) != want {
		t.Errorf("compared %d functions, want %d", len(cases), want)
	}
	count := func(ok func(c *leanReturnStoreCase) bool) int {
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
		ok    func(c *leanReturnStoreCase) bool
	}{
		{"reported, and the run returns the nil", 1, func(c *leanReturnStoreCase) bool { return c.reports && c.returnsNil }},
		{"reported, and the run returns no nil: a deferred literal overwrites it", 1, func(c *leanReturnStoreCase) bool {
			return c.reports && !c.returnsNil
		}},
		{"not reported, and the run returns nil: a deferred literal stores nil", 1, func(c *leanReturnStoreCase) bool {
			return !c.reports && c.returnsNil
		}},
		{"not reported, and the run returns no nil", 1, func(c *leanReturnStoreCase) bool { return !c.reports && !c.returnsNil }},
		{"no deferred literal", 3, func(c *leanReturnStoreCase) bool { return len(c.prog.Deferred) == 0 }},
		{"two deferred literals", 3, func(c *leanReturnStoreCase) bool { return len(c.prog.Deferred) == 2 }},
	}
	for _, e := range []string{"keeps", "setsNil", "setsLit", "setsOut"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *leanReturnStoreCase) bool
		}{"a deferred literal " + e, 3, func(c *leanReturnStoreCase) bool { return slices.Contains(c.prog.Deferred, e) }})
	}
	for _, s := range []string{"nil", "lit", "out"} {
		floors = append(floors, struct {
			name  string
			floor int
			ok    func(c *leanReturnStoreCase) bool
		}{"stores " + s, 3, func(c *leanReturnStoreCase) bool { return c.prog.Stored == s }})
	}
	for _, f := range floors {
		n := count(f.ok)
		t.Logf("%-70s %d", f.name, n)
		if n < f.floor {
			t.Errorf("%s: %d functions, want at least %d", f.name, n, f.floor)
		}
	}
}
