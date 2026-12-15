//go:build leanmodel

// The oracle: it runs the generated functions of the differential tests, on
// every sequence of choices that fits a budget of calls, and records what
// each return statement hands back. The Lean model says which values a run
// of the graph can hand back (proof/Molint/*/Runs.lean), and the tests of
// this family hold the two sets together. This file builds and runs the
// generated code. It is generated code only: the functions of the
// generators, with a call that records before each return, on a runtime of
// our own (internal/leanmodel/rt).
//
// Run it where a program may be run: locally under `sandbox-exec -f
// ~/.claude/hooks/nonet.sb`, and in CI as it is.
//
// The oracle of each rule lives with the differential test of that rule.
// What it calls here is marked shared. The rest is this file's own.
//
//declscope:namespace leanOracle
package internal

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"slices"
	"strconv"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/leanmodel/rt"
)

// leanOracleBudget is how many calls whose value the analyzer cannot see
// (`cond()`, `f()`, ...) a run may make. The Lean model counts the same
// calls (`cost` of `Prog.runs`), so a run that is longer is out of both.
//
//declscope:shared
const leanOracleBudget = 9

// leanOracleDeepBudgets are the budgets the functions that the first could not
// decide run on, one after the other. A run costs about twice as much for
// each call more, so only those functions go on.
var leanOracleDeepBudgets = []int{15, 21, 27}

// leanOracleFuel is how many states the Lean search may follow. A function
// has far fewer, and a search that used it up is reported as cut.
//
//declscope:shared
const leanOracleFuel = 2_000_000

// leanOracleFlavor is what the oracle knows of one kind of generated
// function: the package header, which declares the calls on the runtime, how
// each parameter type is made, and which record fits each result list.
//
//declscope:shared
type leanOracleFlavor struct {
	// header is a package up to its functions, with the package name as its
	// one placeholder.
	header string
	// rec names the record call by the result types, as "*T,error".
	rec map[string]string
	// arg makes an argument by its type, and unused is what a parameter that
	// the function never reads is given.
	arg, unused map[string]string
	// mo is whether the functions import samber/mo.
	mo bool
	// verbatim is whether the functions already carry their records, so
	// that they are written as they are and called with no arguments. A test
	// whose judged value is the one the caller gets, after the deferred
	// calls ran, writes its own recorder.
	verbatim bool
	// esc is whether the functions run on rt.ExploreEsc, which counts the
	// lines of a read from the function's first line. args is the argument
	// list the verbatim functions are called with.
	esc  bool
	args string
	// late is whether a function with named results is recorded after its
	// deferred calls ran, which is what its caller gets. A deferred call that
	// is registered first runs last, so the record is one, and each return
	// only says which return it is. Without it the record is made at the
	// return statement, before the deferred calls.
	late bool
}

// leanOracleFunc is one generated function made ready to run.
type leanOracleFunc struct {
	name string
	// text is the function with a record before each return.
	text string
	// call is what Explore runs.
	call string
	// rets lists the lines of the returns, counted from the first line of
	// the function.
	rets []int
}

// leanOracleRewrite writes a record into each return of a function, and
// says how to call it. A return with operands becomes `return rec(line,
// operands)`, which hands them back unchanged. A bare return becomes
// `rec(line, results...); return`, with the named results as operands.
func leanOracleRewrite(fl *leanOracleFlavor, text string) (*leanOracleFunc, error) {
	const prefix = "package p\n"
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "f.go", prefix+text, 0)
	if err != nil {
		return nil, err
	}
	var decl *ast.FuncDecl
	for _, d := range file.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok {
			decl = fd
		}
	}
	if decl == nil {
		return nil, fmt.Errorf("no function in %q", text)
	}
	var kinds, names []string
	for _, f := range decl.Type.Results.List {
		n := max(len(f.Names), 1)
		for i := range n {
			kinds = append(kinds, leanOracleExpr(f.Type))
			if len(f.Names) > 0 {
				names = append(names, f.Names[i].Name)
			}
		}
	}
	rec, ok := fl.rec[strings.Join(kinds, ",")]
	if !ok {
		return nil, fmt.Errorf("%s: no record for results %v", decl.Name.Name, kinds)
	}
	var rets []*ast.ReturnStmt
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		switch n := n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.ReturnStmt:
			rets = append(rets, n)
		}

		return true
	})
	out := &leanOracleFunc{name: decl.Name.Name}
	edits := make([]leanOracleEdit, 0, len(rets)+1)
	late := fl.late && len(names) > 0
	if late {
		at := fset.Position(decl.Body.Lbrace).Offset - len(prefix) + 1
		edits = append(edits, leanOracleEdit{at, at, fmt.Sprintf("retLine := 0; defer func() { %s(retLine, %s) }(); ", rec, strings.Join(names, ", "))})
	}
	for _, r := range rets {
		line := fset.Position(r.Pos()).Line - 2
		out.rets = append(out.rets, line)
		off := func(p token.Pos) int { return fset.Position(p).Offset - len(prefix) }
		switch {
		case late:
			edits = append(edits, leanOracleEdit{off(r.Pos()), off(r.Pos()), fmt.Sprintf("retLine = %d; ", line)})
		case len(r.Results) > 0:
			edits = append(edits,
				leanOracleEdit{off(r.Results[0].Pos()), off(r.Results[0].Pos()), fmt.Sprintf("%s(%d, ", rec, line)},
				leanOracleEdit{off(r.Results[len(r.Results)-1].End()), off(r.Results[len(r.Results)-1].End()), ")"})
		case len(names) > 0:
			edits = append(edits, leanOracleEdit{off(r.Pos()), off(r.Pos()),
				fmt.Sprintf("%s(%d, %s); ", rec, line, strings.Join(names, ", "))})
		default:
			return nil, fmt.Errorf("%s: a bare return and no named results", decl.Name.Name)
		}
	}
	slices.SortFunc(edits, func(a, b leanOracleEdit) int { return b.at - a.at })
	out.text = text
	for _, e := range edits {
		out.text = out.text[:e.at] + e.insert + out.text[e.end:]
	}
	var args []string
	for _, p := range decl.Type.Params.List {
		typ := leanOracleExpr(p.Type)
		for _, id := range p.Names {
			switch {
			case !leanOracleUses(decl.Body, id.Name):
				args = append(args, fl.unused[typ])
			case fl.arg[typ] != "":
				args = append(args, fl.arg[typ])
			default:
				return nil, fmt.Errorf("%s: no argument of type %s", decl.Name.Name, typ)
			}
		}
	}
	out.call = fmt.Sprintf("%s(%s)", decl.Name.Name, strings.Join(args, ", "))

	return out, nil
}

// leanOracleEdit puts insert in place of text[at:end].
type leanOracleEdit struct {
	at, end int
	insert  string
}

func leanOracleExpr(e ast.Expr) string { return types.ExprString(e) }

// leanOracleUses reports whether body names the variable.
func leanOracleUses(body *ast.BlockStmt, name string) bool {
	found := false
	ast.Inspect(body, func(n ast.Node) bool {
		if id, ok := n.(*ast.Ident); ok && id.Name == name {
			found = true
		}

		return !found
	})

	return found
}

// leanOraclePackage is the functions of one generated package, as the
// analyzer reads them.
//
//declscope:shared
type leanOraclePackage struct {
	name string
	// funcs maps a function name to its source.
	funcs map[string]string
}

// leanOracleExplore builds the functions of the packages with a record in
// each return, runs each on every sequence of choices that fits the budget,
// and returns what each handed back, by "package.function". The source goes
// into a module of its own under t.TempDir().
//
//declscope:shared
func leanOracleExplore(t *testing.T, fl *leanOracleFlavor, pkgs []leanOraclePackage, budget int) map[string]rt.Report {
	t.Helper()
	dir := t.TempDir()
	write := func(name, body string) {
		path := filepath.Join(dir, filepath.FromSlash(name))
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(body), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	gomod := "module oracle\n\ngo 1.27\n"
	if fl.mo {
		gomod += "\nrequire github.com/samber/mo v0.0.0\n\nreplace github.com/samber/mo => ./mo\n"
		leanOracleCopyMo(t, filepath.Join(dir, "mo"))
	}
	write("go.mod", gomod)
	write("rt/rt.go", leanmodel.RuntimeSource)
	var names []string
	for _, pkg := range pkgs {
		var sb strings.Builder
		fmt.Fprintf(&sb, fl.header, pkg.name)
		var drivers []string
		for _, fn := range slices.Sorted(maps.Keys(pkg.funcs)) {
			f := &leanOracleFunc{name: fn, text: pkg.funcs[fn], call: fn + "(" + fl.args + ")"}
			if !fl.verbatim {
				var err error
				if f, err = leanOracleRewrite(fl, pkg.funcs[fn]); err != nil {
					t.Fatalf("%s.%s: %v", pkg.name, fn, err)
				}
			}
			start := strings.Count(sb.String(), "\n") + 1
			sb.WriteString(f.text)
			sb.WriteByte('\n')
			if fl.esc {
				drivers = append(drivers, fmt.Sprintf("\t\trt.ExploreEsc(\"%s.%s\", limit, %d, func() { %s }),\n", pkg.name, fn, start, f.call))
			} else {
				drivers = append(drivers, fmt.Sprintf("\t\trt.Explore(\"%s.%s\", limit, func() { %s }),\n", pkg.name, fn, f.call))
			}
		}
		sb.WriteString("func Oracle(limit int) []rt.Report {\n\treturn []rt.Report{\n")
		for _, d := range drivers {
			sb.WriteString(d)
		}
		sb.WriteString("\t}\n}\n")
		write(pkg.name+"/"+pkg.name+".go", sb.String())
		names = append(names, pkg.name)
	}
	var main strings.Builder
	main.WriteString("package main\n\nimport (\n\t\"os\"\n\t\"strconv\"\n\n\t\"oracle/rt\"\n")
	for _, n := range names {
		fmt.Fprintf(&main, "\t%q\n", "oracle/"+n)
	}
	main.WriteString(")\n\nfunc main() {\n\tlimit, err := strconv.Atoi(os.Args[1])\n\tif err != nil {\n\t\tpanic(err)\n\t}\n")
	main.WriteString("\trun := map[string]func(int) []rt.Report{\n")
	for _, n := range names {
		fmt.Fprintf(&main, "\t\t%q: %s.Oracle,\n", n, n)
	}
	main.WriteString("\t}\n\tfor _, name := range os.Args[2:] {\n\t\trt.Print(run[name](limit)...)\n\t}\n}\n")
	write("main.go", main.String())

	bin := filepath.Join(dir, "oracle.bin")
	build := exec.Command("go", "build", "-tags", "leanmodel", "-o", bin, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "GOFLAGS=", "GOWORK=off", "GOTOOLCHAIN=local", "GOPROXY=off", "CGO_ENABLED=0")
	if out, err := build.CombinedOutput(); err != nil {
		t.Fatalf("building the generated programs: %v\n%s", err, out)
	}

	return leanOracleRunShards(t, bin, names, budget)
}

// leanOracleRunLimit bounds one run of the binary on a group of packages.
// A whole run takes seconds.
const leanOracleRunLimit = 3 * time.Minute

// leanOracleRunShards runs the binary on groups of packages at once.
func leanOracleRunShards(t *testing.T, bin string, names []string, budget int) map[string]rt.Report {
	t.Helper()
	shards := min(runtime.NumCPU(), len(names))
	outs := make([][]byte, shards)
	errs := make([]error, shards)
	var wg sync.WaitGroup
	for s := range shards {
		var group []string
		for i := s; i < len(names); i += shards {
			group = append(group, names[i])
		}
		wg.Add(1)
		go func() {
			defer wg.Done()
			var stderr bytes.Buffer
			// A generated program that never ends would hold the test, and a
			// control, until the CI job's limit. Fail it here, naming the
			// packages, so that a hang shows up as a failure.
			ctx, cancel := context.WithTimeout(context.Background(), leanOracleRunLimit)
			defer cancel()
			cmd := exec.CommandContext(ctx, bin, append([]string{strconv.Itoa(budget)}, group...)...)
			cmd.Stderr = &stderr
			cmd.WaitDelay = 10 * time.Second
			outs[s], errs[s] = cmd.Output()
			if ctx.Err() != nil {
				errs[s] = fmt.Errorf("the generated programs %v did not end within %v", group, leanOracleRunLimit)
			} else if errs[s] != nil {
				errs[s] = fmt.Errorf("%w\n%s", errs[s], stderr.String())
			}
		}()
	}
	wg.Wait()
	reports := make(map[string]rt.Report)
	for s := range shards {
		if errs[s] != nil {
			t.Fatalf("running the generated programs: %v", errs[s])
		}
		for line := range bytes.Lines(outs[s]) {
			var r rt.Report
			if err := json.Unmarshal(line, &r); err != nil {
				t.Fatalf("a report that is not JSON: %q: %v", line, err)
			}
			reports[r.Fn] = r
		}
	}

	return reports
}

// leanOracleCopyMo copies the stub of samber/mo that the analyzer's own
// tests use into dst, as a module.
func leanOracleCopyMo(t *testing.T, dst string) {
	t.Helper()
	src := filepath.Join("..", "testdata", "src", "github.com", "samber", "mo")
	entries, err := os.ReadDir(src)
	if err != nil {
		t.Fatal(err)
	}
	if err := os.MkdirAll(dst, 0o755); err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		b, err := os.ReadFile(filepath.Join(src, e.Name()))
		if err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(dst, e.Name()), b, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(dst, "go.mod"), []byte("module github.com/samber/mo\n\ngo 1.27\n"), 0o644); err != nil {
		t.Fatal(err)
	}
}

// leanOracleStarts is the line of `func name(` of each function in the file
// of a package, from 1.
//
//declscope:shared
func leanOracleStarts(t *testing.T, dir, pkg string) map[string]int {
	t.Helper()
	b, err := os.ReadFile(filepath.Join(dir, "src", pkg, pkg+".go"))
	if err != nil {
		t.Fatal(err)
	}
	starts := make(map[string]int)
	for i, line := range strings.Split(string(b), "\n") {
		if rest, ok := strings.CutPrefix(line, "func "); ok {
			if name, _, ok := strings.Cut(rest, "("); ok {
				starts[name] = i + 1
			}
		}
	}

	return starts
}

// leanOracleSet is a set of what a return handed back: [first result is the
// zero value, second result is bad]. A function with one result has the
// second always false.
//
//declscope:shared
type leanOracleSet map[[2]bool]bool

// leanOracleObserved is what the runs of one return handed back. clean holds
// the runs that took no bad value from outside, so that a bad result in them
// came from a constant.
//
//declscope:shared
type leanOracleObserved struct {
	any, clean leanOracleSet
}

//declscope:shared
func leanOracleObserve(r rt.Report, line int) *leanOracleObserved {
	o := &leanOracleObserved{any: make(leanOracleSet), clean: make(leanOracleSet)}
	for _, ob := range r.Obs {
		if ob.Ret != line {
			continue
		}
		key := [2]bool{ob.Nil, ob.Bad}
		o.any[key] = true
		if !ob.TaintP && !ob.TaintS {
			o.clean[key] = true
		}
	}

	return o
}

// leanOracleVals writes a set of values: "nil" is the zero value, and "val"
// is not.
//
//declscope:shared
func leanOracleVals(vals ...string) leanOracleSet {
	set := make(leanOracleSet)
	for _, v := range vals {
		set[[2]bool{v == "nil", false}] = true
	}

	return set
}
