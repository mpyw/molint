//go:build leanmodel

// What the differential tests of every rule share: the shape of a generated
// function, the statement weights and the header of the pairing generator,
// which the nil value and memory generators build on, and what the readers
// ask of an SSA value.
//
//declscope:shared // the differential tests and the oracles of every rule use them

package internal

import (
	"encoding/json"
	"go/types"
	"math/rand/v2"

	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/nilcheck"
)

const (
	// leanMaxDepth is how deep ifs, loops and switches nest.
	leanMaxDepth = 4
	// leanCheckedPercent is the share of functions that check u.
	//
	//declscope:private
	leanCheckedPercent = 30
)

// leanHeader is what each generated package declares: the two types, and the
// calls that give a value the analyzer cannot see into. The one placeholder
// is the package name.
const leanHeader = `package %s

type T struct{}

type E struct{}

func (*E) Error() string { return "e" }

func cond() bool { return true }

func f() *T { return &T{} }

func g() error { return nil }

func h() bool { return true }

`

// leanFunc is one generated function.
type leanFunc struct {
	name string
	text string
}

// leanWeights is how often a function's generator picks each kind of
// statement and each kind of operand. They differ from function to function,
// so that some functions are made of assignments and others of checks.
type leanWeights struct {
	assign, branch, check, loop, sw, ret, brk int
	// pointer operands: nil, &T{}, f(), the parameter.
	nilU, litU, outU, paramU int
	// second operands: the bad constant, the good one, a call, the parameter.
	badS, goodS, outS, paramS int
}

func leanDraw(r *rand.Rand) leanWeights {
	// Most functions have no check of u at all. A check holds the
	// analyzer to what no edge slot says, and the test skips the program,
	// so the ones that have a check are kept to a share.
	check := 0
	if r.IntN(100) < leanCheckedPercent {
		check = 1 + r.IntN(4)
	}

	return leanWeights{
		assign: 20 + r.IntN(30),
		branch: 10 + r.IntN(30),
		check:  check,
		loop:   r.IntN(20),
		sw:     r.IntN(12),
		ret:    r.IntN(8),
		brk:    r.IntN(10),
		nilU:   1 + r.IntN(5),
		litU:   1 + r.IntN(5),
		outU:   1 + r.IntN(5),
		paramU: r.IntN(2),
		badS:   1 + r.IntN(5),
		goodS:  1 + r.IntN(5),
		outS:   1 + r.IntN(5),
		paramS: r.IntN(2),
	}
}

// leanOption is one kind of statement, with how often it is picked.
type leanOption struct {
	weight int
	emit   func() bool
}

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
