//go:build leanmodel

//declscope:namespace leanNilValue
package internal

import (
	"fmt"
	"math/rand/v2"
	"slices"
	"strings"
)

// leanNilValueVars are the pointer variables of a generated function. Each is a φ
// wherever two paths meet, so a block can have several.
var leanNilValueVars = []string{"u", "w", "x"}

// leanNilValueFixed are programs that need a chain of φs the random statements
// seldom make, each with the shape it stands for.
//
// Cycle is a loop whose two φs take each other, so judging one meets the
// other and then the first again. Memo3 has a φ that is judged first under
// the assumption that a cycle brings no nil (the loop φ is being judged, and
// its nil edge comes after the edge that reaches the φ), and judged again by
// the next return: an answer remembered from the first must not be kept.
// Memo and Memo2 are the same in a loop of swaps.
var leanNilValueFixed = []leanFunc{
	{name: "Swap", text: `func Swap(p *T, k bool) *T {
	a, b := &T{}, &T{}
	for cond() {
		a, b = b, nil
	}
	return a
}
`},
	{name: "Cycle", text: `func Cycle(p *T, k bool) *T {
	a, b := &T{}, &T{}
	for cond() {
		a, b = b, a
	}
	return a
}
`},
	{name: "Memo", text: `func Memo(p *T, k bool) *T {
	a, b := f(), &T{}
	for cond() {
		a, b = b, a
		if k {
			a = nil
		}
	}
	if k {
		return b
	}
	return a
}
`},
	{name: "Memo2", text: `func Memo2(p *T, k bool) *T {
	a, b := &T{}, &T{}
	for cond() {
		if k {
			b = a
		} else {
			a = b
		}
		if cond() {
			a = nil
		}
	}
	if k {
		return b
	}
	return a
}
`},
	{name: "Memo3", text: `func Memo3(p *T, k bool) *T {
	y := f()
	for cond() {
		if cond() {
			return y
		}
		x := y
		if cond() {
			x = f()
		}
		if cond() {
			return x
		}
		if k {
			y = x
			continue
		}
		y = nil
	}
	return &T{}
}
`},
	{name: "CheckStops", text: `func CheckStops(p *T, k bool) *T {
	var q *T
	if cond() {
		q = f()
	}
	if q == nil {
		q = &T{}
	}
	return q
}
`},
	{name: "LoopCheck", text: `func LoopCheck(p *T, k bool) *T {
	var a, b *T = &T{}, nil
	for cond() {
		if b != nil {
			a = b
		}
		b = &T{}
	}
	return a
}
`},
	{name: "Dead", text: `func Dead(p *T, k bool) *T {
	q := &T{}
	if q == nil {
		return q
	}
	return p
}
`},
}

// leanNilValueWeights is how often a function's generator picks each kind of
// statement and each kind of operand. They differ from function to
// function, so that some functions are made of assignments and others of
// checks.
type leanNilValueWeights struct {
	assign, swap, branch, check, loop, sw, ret, brk int
	// operands: nil, &T{}, f(), the parameter, another variable.
	nilOp, litOp, outOp, paramOp, otherOp int
	// vars is how many of the variables the function uses.
	vars int
}

func leanNilValueDraw(r *rand.Rand) leanNilValueWeights {
	return leanNilValueWeights{
		assign:  20 + r.IntN(30),
		swap:    r.IntN(12),
		branch:  10 + r.IntN(30),
		check:   r.IntN(10),
		loop:    r.IntN(20),
		sw:      r.IntN(10),
		ret:     r.IntN(8),
		brk:     r.IntN(10),
		nilOp:   1 + r.IntN(5),
		litOp:   1 + r.IntN(5),
		outOp:   1 + r.IntN(5),
		paramOp: r.IntN(2),
		otherOp: 1 + r.IntN(6),
		vars:    2 + r.IntN(2),
	}
}

// leanNilValueGen writes the body of one function.
type leanNilValueGen struct {
	r      *rand.Rand
	w      leanNilValueWeights
	budget int
	sb     strings.Builder
}

// leanNilValueGenerate returns n functions, named N0, N1 and so on, from the seed.
func leanNilValueGenerate(seed uint64, n int) []leanFunc {
	r := rand.New(rand.NewPCG(seed, 0x2545f4914f6cdd1d))
	funcs := make([]leanFunc, n)
	for i := range funcs {
		g := &leanNilValueGen{r: r, w: leanNilValueDraw(r), budget: 3 + r.IntN(26)}
		name := fmt.Sprintf("N%d", i)
		funcs[i] = leanFunc{name: name, text: g.function(name)}
	}

	return funcs
}

func (g *leanNilValueGen) vars() []string { return leanNilValueVars[:g.w.vars] }

func (g *leanNilValueGen) variable() string { return g.vars()[g.r.IntN(g.w.vars)] }

func (g *leanNilValueGen) function(name string) string {
	fmt.Fprintf(&g.sb, "func %s(p *T, k bool) *T {\n", name)
	for _, v := range g.vars() {
		g.line(1, "var %s *T = %s", v, g.initial())
		g.line(1, "_ = %s", v)
	}
	if !g.block(1, false, 2+g.r.IntN(4)) {
		g.line(1, "return %s", g.result())
	}
	g.sb.WriteString("}\n")

	return g.sb.String()
}

func (g *leanNilValueGen) line(depth int, format string, args ...any) {
	g.sb.WriteString(strings.Repeat("\t", depth))
	fmt.Fprintf(&g.sb, format, args...)
	g.sb.WriteByte('\n')
}

// block writes up to n statements, and reports whether the last one ends the
// block: a return, or a break.
func (g *leanNilValueGen) block(depth int, breakable bool, n int) bool {
	for range n {
		if g.stmt(depth, breakable) {
			return true
		}
	}

	return false
}

func (g *leanNilValueGen) stmt(depth int, breakable bool) bool {
	g.budget--
	w := g.w
	options := []leanOption{
		{w.assign, func() bool { g.assign(depth); return false }},
		{w.swap, func() bool { g.swap(depth); return false }},
		{w.ret, func() bool { g.line(depth, "return %s", g.result()); return true }},
		{w.check, func() bool { g.checkReturn(depth); return false }},
		{2 * w.check, func() bool { g.checkAssign(depth); return false }},
		{w.check, func() bool { g.guard(depth, breakable); return false }},
	}
	if g.budget > 0 && depth <= leanMaxDepth {
		options = append(options,
			leanOption{w.branch, func() bool { g.branch(depth, breakable); return false }},
			leanOption{w.loop, func() bool { g.loop(depth); return false }},
			leanOption{w.sw, func() bool { g.switchStmt(depth); return false }},
		)
	}
	if breakable {
		options = append(options,
			leanOption{w.brk, func() bool { g.line(depth, "break"); return true }},
			leanOption{w.check, func() bool { g.checkBreak(depth); return false }},
		)
	}
	total := 0
	for _, o := range options {
		total += o.weight
	}
	roll := g.r.IntN(total)
	for _, o := range options {
		if roll < o.weight {
			return o.emit()
		}
		roll -= o.weight
	}

	panic("unreachable: the assignment has a weight")
}

// assign writes a value into one variable, or into two.
func (g *leanNilValueGen) assign(depth int) {
	switch g.r.IntN(10) {
	case 0:
		g.line(depth, "_ = cond()")
	case 1, 2:
		g.line(depth, "%s, %s = %s, %s", g.variable(), g.variable(), g.operand(""), g.operand(""))
	default:
		v := g.variable()
		g.line(depth, "%s = %s", v, g.operand(v))
	}
}

// swap writes a parallel assignment that makes one variable's φ take the
// others', as `a, b = b, nil` does.
func (g *leanNilValueGen) swap(depth int) {
	vs := g.vars()
	switch {
	case len(vs) > 2 && g.r.IntN(3) == 0:
		g.line(depth, "u, w, x = w, x, u")
	case g.r.IntN(2) == 0:
		g.line(depth, "u, w = w, u")
	default:
		g.line(depth, "u, w = w, %s", g.operand(""))
	}
}

// guard writes a call that sets a variable, and a check of it that leaves.
func (g *leanNilValueGen) guard(depth int, breakable bool) {
	v := g.variable()
	g.line(depth, "%s = f()", v)
	if breakable && g.r.IntN(2) == 0 {
		g.checkBreakOf(depth, v)
	} else {
		g.checkReturnOf(depth, v)
	}
}

func (g *leanNilValueGen) checkReturn(depth int) { g.checkReturnOf(depth, g.variable()) }

// checkReturnOf writes a check of v that returns on one side. It often
// returns v itself, the case that the check decides.
func (g *leanNilValueGen) checkReturnOf(depth int, v string) {
	g.line(depth, "if %s %s nil {", v, g.compare())
	if g.r.IntN(2) == 0 {
		g.line(depth+1, "return %s", v)
	} else {
		g.line(depth+1, "return %s", g.result())
	}
	g.line(depth, "}")
}

func (g *leanNilValueGen) checkBreak(depth int) { g.checkBreakOf(depth, g.variable()) }

// checkBreakOf writes a check of v that leaves the loop or switch on one side.
func (g *leanNilValueGen) checkBreakOf(depth int, v string) {
	g.line(depth, "if %s %s nil {", v, g.compare())
	g.line(depth+1, "break")
	g.line(depth, "}")
}

// checkAssign writes a check of one variable around an assignment that may
// take the same variable or another: `if u == nil { u = def }`, or
// `if u != nil { w = u }`.
func (g *leanNilValueGen) checkAssign(depth int) {
	v := g.variable()
	g.line(depth, "if %s %s nil {", v, g.compare())
	t := g.variable()
	if g.r.IntN(2) == 0 {
		g.line(depth+1, "%s = %s", t, g.operand(t))
	} else {
		g.line(depth+1, "%s = %s", t, v)
	}
	if g.r.IntN(3) == 0 {
		g.line(depth, "} else {")
		t := g.variable()
		g.line(depth+1, "%s = %s", t, g.operand(t))
	}
	g.line(depth, "}")
}

func (g *leanNilValueGen) compare() string {
	if g.r.IntN(2) == 0 {
		return "=="
	}

	return "!="
}

// branch writes an if, on a call or on a check of a variable, with or
// without an else.
func (g *leanNilValueGen) branch(depth int, breakable bool) {
	switch {
	case g.w.check > 0 && g.r.IntN(4) == 0:
		g.line(depth, "if %s %s nil {", g.variable(), g.compare())
	default:
		g.line(depth, "if cond() {")
	}
	g.block(depth+1, breakable, 1+g.r.IntN(3))
	if g.r.IntN(2) == 0 {
		g.line(depth, "} else {")
		g.block(depth+1, breakable, 1+g.r.IntN(3))
	}
	g.line(depth, "}")
}

// loop writes a for loop, and may leave it at once when a variable is or is
// not nil.
func (g *leanNilValueGen) loop(depth int) {
	g.line(depth, "for cond() {")
	if g.w.check > 0 && g.r.IntN(3) == 0 {
		g.checkBreak(depth + 1)
	}
	g.block(depth+1, true, 1+g.r.IntN(4))
	g.line(depth, "}")
}

func (g *leanNilValueGen) switchStmt(depth int) {
	g.line(depth, "switch {")
	g.line(depth, "case cond():")
	g.block(depth+1, true, 1+g.r.IntN(3))
	if g.r.IntN(3) == 0 {
		g.line(depth, "case cond():")
		g.block(depth+1, true, 1+g.r.IntN(3))
	}
	g.line(depth, "default:")
	g.block(depth+1, true, 1+g.r.IntN(3))
	g.line(depth, "}")
}

// operand is a value for a variable. self is the variable being assigned,
// or "" for none: it is never its own operand, which would be no change.
func (g *leanNilValueGen) operand(self string) string {
	w := g.w
	roll := g.r.IntN(w.nilOp + w.litOp + w.outOp + w.paramOp + w.otherOp)
	switch {
	case roll < w.nilOp:
		return "nil"
	case roll < w.nilOp+w.litOp:
		return "&T{}"
	case roll < w.nilOp+w.litOp+w.outOp:
		return "f()"
	case roll < w.nilOp+w.litOp+w.outOp+w.paramOp:
		return "p"
	}
	for range 4 {
		if v := g.variable(); v != self {
			return v
		}
	}

	return "nil"
}

// initial is the value a variable starts with: one that is no variable.
func (g *leanNilValueGen) initial() string {
	for range 8 {
		if o := g.operand(""); !slices.Contains(leanNilValueVars, o) {
			return o
		}
	}

	return "nil"
}

// result is what a return gives: a variable, or a value that is not one.
func (g *leanNilValueGen) result() string {
	if g.r.IntN(3) == 0 {
		return g.operand("")
	}

	return g.variable()
}
