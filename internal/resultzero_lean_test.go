//go:build leanmodel

// The differential test of result-zero. The rule runs the tracer of the nil
// value rule with the zero mo.Result in place of nil (checkResultZero in
// internal/resultzero.go), so it is held to the same Lean model, the one in
// proof/Molint/NilValue. This file gives the dialect: the generated
// functions of TestNilValueAgreesWithLean, written with a mo.Result in place
// of a pointer, mo.Ok(v) for `&T{}` and the zero Result for nil. A return of
// a Result is a use, and the analyzer reports it at the return's position.
//
//declscope:namespace lean
package internal

import (
	"go/types"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/rule"
)

// leanResultHeader is what each generated package declares. The one
// placeholder is the package name.
const leanResultHeader = `package %s

import "github.com/samber/mo"

func cond() bool { return true }

func f() mo.Result[int] { return mo.Ok(1) }

`

// leanMoPath is the import path of samber/mo, from the stub the analyzer's
// own tests use.
const leanMoPath = "github.com/samber/mo"

// leanNilResult is the dialect of result-zero: a mo.Result, and its zero.
var leanNilResult = &leanNilDialect{
	rule:   rule.ResultZero,
	prefix: "rz",
	fixed:  "rzfixed",
	header: leanResultHeader,
	source: strings.NewReplacer(
		"*T", "mo.Result[int]",
		"&T{}", "mo.Ok(2)",
		"nil", "(mo.Result[int]{})",
	).Replace,
	is: func(t types.Type) bool {
		n, ok := t.(*types.Named)

		return ok && n.Obj().Name() == "Result" && n.Obj().Pkg() != nil && n.Obj().Pkg().Path() == leanMoPath
	},
	leaf: func(v ssa.Value) string {
		switch v := v.(type) {
		case *ssa.Const:
			// The zero constant of a struct has no value.
			if v.Value == nil {
				return "bad"
			}
		case *ssa.Call:
			if leanIsMoBuilder(v) {
				return "built"
			}

			return "out"
		case *ssa.Parameter:
			return "out"
		}

		return ""
	},
	setup: func(t *testing.T, dir string) {
		t.Helper()
		src := filepath.Join("..", "testdata", "src", filepath.FromSlash(leanMoPath))
		dst := filepath.Join(dir, "src", filepath.FromSlash(leanMoPath))
		if err := os.MkdirAll(dst, 0o755); err != nil {
			t.Fatal(err)
		}
		entries, err := os.ReadDir(src)
		if err != nil {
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
	},
}

// leanIsMoBuilder reports whether c calls mo.Ok or mo.Err, which make a
// Result that is not the zero constant.
func leanIsMoBuilder(c *ssa.Call) bool {
	fn := c.Call.StaticCallee()
	if fn == nil {
		return false
	}
	if origin := fn.Origin(); origin != nil {
		fn = origin
	}

	return fn.Pkg != nil && fn.Pkg.Pkg.Path() == leanMoPath && (fn.Name() == "Ok" || fn.Name() == "Err")
}

func TestResultZeroAgreesWithLean(t *testing.T) { leanNilAgrees(t, leanNilResult) }
