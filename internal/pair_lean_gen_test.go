//go:build leanmodel

//declscope:namespace lean
package internal

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

const (
	// leanMaxDepth is how deep ifs, loops and switches nest.
	leanMaxDepth = 4
	// leanCheckedPercent is the share of functions that check u.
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

// leanFixedSource is the program that the analyzer reported wrongly before
// issue #65 was fixed: u and err are φs of different blocks, a loop header's
// and a join's.
const leanFixedSource = `func Mismatched(b bool) (*T, error) {
	u, err := &T{}, error(nil)
	for cond() {
		u, err = nil, &E{}
	}
	if b {
		u = &T{}
	}
	return u, err
}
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

// leanGen writes the body of one function.
type leanGen struct {
	r *rand.Rand
	w leanWeights
	// boolS is true when the second result is a bool, and false for an error.
	boolS  bool
	budget int
	sb     strings.Builder
}

// leanGenerate returns n functions, named F0, F1 and so on, from the seed.
func leanGenerate(seed uint64, n int) []leanFunc {
	r := rand.New(rand.NewPCG(seed, 0x9e3779b97f4a7c15))
	funcs := make([]leanFunc, n)
	for i := range funcs {
		g := &leanGen{r: r, w: leanDraw(r), boolS: r.IntN(2) == 0, budget: 3 + r.IntN(26)}
		name := fmt.Sprintf("F%d", i)
		funcs[i] = leanFunc{name: name, text: g.function(name)}
	}

	return funcs
}

func (g *leanGen) function(name string) string {
	second := "error"
	if g.boolS {
		second = "bool"
	}
	fmt.Fprintf(&g.sb, "func %s(p *T, e error, k bool) (*T, %s) {\n", name, second)
	fmt.Fprintf(&g.sb, "\tvar u *T = %s\n", g.pointer())
	fmt.Fprintf(&g.sb, "\tvar s %s = %s\n", second, g.second())
	if !g.block(1, false, 2+g.r.IntN(4)) {
		// A check just before the last return has no join after it that it
		// could reach, so the model can read it.
		if g.w.check > 0 && g.r.IntN(3) == 0 {
			g.checkReturn(1)
		}
		g.line(1, "return u, s")
	}
	g.sb.WriteString("}\n")

	return g.sb.String()
}

func (g *leanGen) line(depth int, format string, args ...any) {
	g.sb.WriteString(strings.Repeat("\t", depth))
	fmt.Fprintf(&g.sb, format, args...)
	g.sb.WriteByte('\n')
}

// block writes up to n statements, and reports whether the last one ends the
// block: a return, or a break.
func (g *leanGen) block(depth int, breakable bool, n int) bool {
	for range n {
		if g.stmt(depth, breakable) {
			return true
		}
	}

	return false
}

// leanOption is one kind of statement, with how often it is picked.
type leanOption struct {
	weight int
	emit   func() bool
}

func (g *leanGen) stmt(depth int, breakable bool) bool {
	g.budget--
	w := g.w
	options := []leanOption{
		{w.assign, func() bool { g.assign(depth); return false }},
		{w.ret, func() bool { g.line(depth, "return u, s"); return true }},
		{w.check, func() bool { g.checkEmpty(depth); return false }},
		{2 * w.check, func() bool { g.checkReturn(depth); return false }},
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
			leanOption{2 * w.check, func() bool { g.checkBreak(depth); return false }},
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

// assign writes a value into u, into s, into both, or into neither.
func (g *leanGen) assign(depth int) {
	switch g.r.IntN(20) {
	case 0:
		g.line(depth, "_ = cond()")
	case 1, 2, 3, 4, 5, 6:
		g.line(depth, "u = %s", g.pointer())
	case 7, 8, 9, 10, 11, 12:
		g.line(depth, "s = %s", g.second())
	case 13, 14, 15:
		g.line(depth, "u, s = nil, %s", g.badSecond())
	default:
		g.line(depth, "u, s = %s, %s", g.pointer(), g.second())
	}
}

// guard writes a call that sets u, and a check of it that leaves.
func (g *leanGen) guard(depth int, breakable bool) {
	g.line(depth, "u = f()")
	if breakable && g.r.IntN(2) == 0 {
		g.checkBreak(depth)
	} else {
		g.checkReturn(depth)
	}
}

// checkReturn writes a check of u that returns on one side.
func (g *leanGen) checkReturn(depth int) {
	g.line(depth, "if u %s nil {", g.compare())
	g.line(depth+1, "return u, s")
	g.line(depth, "}")
}

// checkBreak writes a check of u that leaves the loop or switch on one side.
func (g *leanGen) checkBreak(depth int) {
	g.line(depth, "if u %s nil {", g.compare())
	g.line(depth+1, "break")
	g.line(depth, "}")
}

// checkEmpty writes a check of u that does nothing on either side.
func (g *leanGen) checkEmpty(depth int) {
	g.line(depth, "if u %s nil {", g.compare())
	g.line(depth, "}")
}

func (g *leanGen) compare() string {
	if g.r.IntN(2) == 0 {
		return "=="
	}

	return "!="
}

// branch writes an if, on a call or on a check of u, with or without an else.
func (g *leanGen) branch(depth int, breakable bool) {
	switch {
	case g.w.check > 0 && g.r.IntN(5) == 0:
		g.line(depth, "if u %s nil {", g.compare())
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

// loop writes a for loop, and may leave it at once when u is or is not nil.
func (g *leanGen) loop(depth int) {
	g.line(depth, "for cond() {")
	if g.w.check > 0 && g.r.IntN(3) == 0 {
		g.checkBreak(depth + 1)
	}
	g.block(depth+1, true, 1+g.r.IntN(4))
	g.line(depth, "}")
}

func (g *leanGen) switchStmt(depth int) {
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

// pointer is an operand for u. Each call is a new value.
func (g *leanGen) pointer() string {
	w := g.w
	roll := g.r.IntN(w.nilU + w.litU + w.outU + w.paramU)
	switch {
	case roll < w.nilU:
		return "nil"
	case roll < w.nilU+w.litU:
		return "&T{}"
	case roll < w.nilU+w.litU+w.outU:
		return "f()"
	}

	return "p"
}

// second is an operand for s.
func (g *leanGen) second() string {
	w := g.w
	roll := g.r.IntN(w.badS + w.goodS + w.outS + w.paramS)
	switch {
	case roll < w.badS:
		return g.badSecond()
	case roll < w.badS+w.goodS:
		return g.goodSecond()
	case roll < w.badS+w.goodS+w.outS:
		if g.boolS {
			return "h()"
		}
		return "g()"
	}
	if g.boolS {
		return "k"
	}

	return "e"
}

func (g *leanGen) badSecond() string {
	if g.boolS {
		return "true"
	}

	return "nil"
}

func (g *leanGen) goodSecond() string {
	if g.boolS {
		return "false"
	}

	return "&E{}"
}
