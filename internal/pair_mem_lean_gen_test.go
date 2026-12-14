//go:build leanmodel

//declscope:namespace lean
package internal

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// leanMemHeader is what each package of the memory test declares, on top of
// leanHeader: a call that takes the address of a variable, so that it
// escapes.
const leanMemHeader = `func keep(...any) {}

`

// leanMemStyle is how a generated function keeps u and s in memory.
type leanMemStyle int

const (
	// leanMemNamed has named results and a defer, so SSA keeps the results
	// in memory, and a return with no operands loads them.
	leanMemNamed leanMemStyle = iota
	// leanMemCaptured has two variables that a function literal captures,
	// and unnamed results.
	leanMemCaptured
	numLeanMemStyles
)

// leanMemWeights is how often the generator of a function picks each kind
// of statement and operand.
type leanMemWeights struct {
	leanWeights
	// load is a copy of u or s into a temporary, store a temporary written
	// back, and ret the kinds of return.
	load, store int
	// temp is an assignment of a value to a temporary, and restore a load
	// of a variable that is stored back at once.
	temp, restore int
}

func leanMemDraw(r *rand.Rand) leanMemWeights {
	w := leanMemWeights{leanWeights: leanDraw(r)}
	w.load = 4 + r.IntN(12)
	w.store = r.IntN(10)
	w.temp = 4 + r.IntN(12)
	w.restore = r.IntN(6)

	return w
}

// leanMemGen writes the body of one function over u and s in memory.
type leanMemGen struct {
	r     *rand.Rand
	w     leanMemWeights
	style leanMemStyle
	// boolS is true when the second result is a bool, and false for an error.
	boolS bool
	// bare is true when a return has no operands: only named results.
	bare   bool
	budget int
	// temps is how many temporaries of each kind the function declares.
	temps int
	// rounds picks where a loop of rounds goes (rounds), and what it
	// writes. It is a stream of its own, so that the other statements are
	// drawn as they were before it.
	rounds *rand.Rand
	sb     strings.Builder
}

// leanMemGenerate returns n functions, named M0, M1 and so on.
func leanMemGenerate(seed uint64, n int) []leanFunc {
	r := rand.New(rand.NewPCG(seed, 0x2545f4914f6cdd1d))
	rounds := rand.New(rand.NewPCG(seed, 0x9e3779b97f4a7c15))
	funcs := make([]leanFunc, n)
	for i := range funcs {
		g := &leanMemGen{
			r:      r,
			w:      leanMemDraw(r),
			style:  leanMemStyle(r.IntN(int(numLeanMemStyles))),
			boolS:  r.IntN(2) == 0,
			budget: 3 + r.IntN(24),
			temps:  1 + r.IntN(3),
			rounds: rounds,
		}
		g.bare = g.style == leanMemNamed && r.IntN(3) != 0
		name := fmt.Sprintf("M%d", i)
		funcs[i] = leanFunc{name: name, text: g.function(name)}
	}

	return funcs
}

func (g *leanMemGen) second() string {
	if g.boolS {
		return "bool"
	}

	return "error"
}

func (g *leanMemGen) function(name string) string {
	switch g.style {
	case leanMemNamed:
		fmt.Fprintf(&g.sb, "func %s(p *T, e error, k bool) (u *T, s %s) {\n", name, g.second())
	default:
		fmt.Fprintf(&g.sb, "func %s(p *T, e error, k bool) (*T, %s) {\n", name, g.second())
		g.line(1, "var u *T = %s", g.pointer())
		g.line(1, "var s %s = %s", g.second(), g.secondValue())
	}
	g.capture()
	for i := range g.temps {
		g.line(1, "var a%d *T", i)
		g.line(1, "var b%d %s", i, g.second())
	}
	for i := range g.temps {
		g.line(1, "_, _ = a%d, b%d", i, i)
	}
	if g.style == leanMemNamed && g.r.IntN(2) == 0 {
		g.line(1, "u, s = %s, %s", g.pointer(), g.secondValue())
	}
	switch {
	case g.w.store > 0 && g.rounds.IntN(16) == 0:
		g.roundsLoop(1)
		g.ret(1)
	case !g.block(1, 0, false, 2+g.r.IntN(5)):
		g.ret(1)
	}
	g.sb.WriteString("}\n")

	return g.sb.String()
}

// capture writes what puts the variables in memory: a defer, or a function
// literal, that loads them, and sometimes stores or takes the address.
func (g *leanMemGen) capture() {
	parts := []string{"_ = u", "_ = s"}
	// A named result is used by being a result, a variable is not.
	if g.style == leanMemNamed {
		switch g.r.IntN(6) {
		case 0:
			parts = []string{"_ = s"}
		case 1:
			parts = []string{"_ = u"}
		}
	}
	switch g.r.IntN(7) {
	case 0:
		parts = append(parts, "s = "+g.secondValue())
	case 1:
		parts = append(parts, "u = "+g.pointer())
	}
	body := strings.Join(parts, "; ")
	if g.style == leanMemNamed || g.r.IntN(2) == 0 {
		g.line(1, "defer func() { %s }()", body)
	} else {
		g.line(1, "lit := func() { %s }", body)
		g.line(1, "_ = lit")
	}
	switch g.r.IntN(12) {
	case 0:
		g.line(1, "keep(&s)")
	case 1:
		g.line(1, "keep(&u)")
	}
}

func (g *leanMemGen) line(depth int, format string, args ...any) {
	g.sb.WriteString(strings.Repeat("\t", depth))
	fmt.Fprintf(&g.sb, format, args...)
	g.sb.WriteByte('\n')
}

// block writes up to n statements, and reports whether the last one ends the
// block. loops is how many loops enclose it.
func (g *leanMemGen) block(depth, loops int, breakable bool, n int) bool {
	for range n {
		if g.stmt(depth, loops, breakable) {
			return true
		}
	}

	return false
}

func (g *leanMemGen) stmt(depth, loops int, breakable bool) bool {
	g.budget--
	w := g.w
	options := []leanOption{
		{w.assign, func() bool { g.assign(depth); return false }},
		{w.ret, func() bool { g.ret(depth); return true }},
		{w.load, func() bool { g.load(depth); return false }},
		{w.temp, func() bool { g.assignTemp(depth); return false }},
		{w.check, func() bool { g.checkTemp(depth); return false }},
		{w.store, func() bool { g.store(depth); return false }},
		{w.restore, func() bool { g.restore(depth); return false }},
	}
	if g.budget > 0 && depth <= leanMaxDepth {
		options = append(options,
			leanOption{w.branch, func() bool { g.branch(depth, loops, breakable); return false }},
			leanOption{w.loop, func() bool { g.loop(depth, loops); return false }},
			leanOption{w.sw, func() bool { g.switchStmt(depth, loops); return false }},
		)
	}
	if breakable {
		options = append(options, leanOption{w.brk, func() bool { g.line(depth, "break"); return true }})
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

// temp is the name of one of the temporaries of a kind: "a" for pointers, "b"
// for second results.
func (g *leanMemGen) temp(kind string) string { return fmt.Sprintf("%s%d", kind, g.r.IntN(g.temps)) }

// assign writes a value into u, into s, into both, or into neither.
func (g *leanMemGen) assign(depth int) {
	switch g.r.IntN(20) {
	case 0:
		g.line(depth, "_ = cond()")
	case 1, 2, 3, 4, 5, 6:
		g.line(depth, "u = %s", g.pointer())
	case 7, 8, 9, 10, 11, 12:
		g.line(depth, "s = %s", g.secondValue())
	case 13, 14, 15:
		g.line(depth, "u, s = nil, %s", g.badSecond())
	default:
		g.line(depth, "u, s = %s, %s", g.pointer(), g.secondValue())
	}
}

// load copies u or s into a temporary, which a return may give later.
func (g *leanMemGen) load(depth int) {
	switch g.r.IntN(4) {
	case 0:
		g.line(depth, "%s = u", g.temp("a"))
	case 1:
		g.line(depth, "%s = s", g.temp("b"))
	case 2:
		g.line(depth, "%s, %s = u, s", g.temp("a"), g.temp("b"))
	default:
		g.line(depth, "%s = s", g.temp("b"))
	}
}

// assignTemp writes a value into a temporary. A temporary that two branches
// write is a φ-node.
func (g *leanMemGen) assignTemp(depth int) {
	if g.r.IntN(2) == 0 {
		g.line(depth, "%s = %s", g.temp("a"), g.pointer())
	} else {
		g.line(depth, "%s = %s", g.temp("b"), g.secondValue())
	}
}

// restore loads a variable into a temporary and stores it back.
func (g *leanMemGen) restore(depth int) {
	if g.r.IntN(2) == 0 {
		a := g.temp("a")
		g.line(depth, "%s = u", a)
		g.line(depth, "u = %s", a)
	} else {
		b := g.temp("b")
		g.line(depth, "%s = s", b)
		g.line(depth, "s = %s", b)
	}
}

// store writes a temporary back into its variable, as a restore.
func (g *leanMemGen) store(depth int) {
	if g.r.IntN(2) == 0 {
		g.line(depth, "u = %s", g.temp("a"))
	} else {
		g.line(depth, "s = %s", g.temp("b"))
	}
}

// checkTemp checks a temporary, and returns on one side.
func (g *leanMemGen) checkTemp(depth int) {
	a := g.temp("a")
	g.line(depth, "if %s %s nil {", a, g.compare())
	g.ret(depth + 1)
	g.line(depth, "}")
}

func (g *leanMemGen) compare() string {
	if g.r.IntN(2) == 0 {
		return "=="
	}

	return "!="
}

// ret writes a return: bare when the results are named, and otherwise with
// operands that are the variables, temporaries, or values.
func (g *leanMemGen) ret(depth int) {
	if g.bare {
		g.line(depth, "return")

		return
	}
	pick := func(variable, kind string, value func() string) string {
		switch g.r.IntN(5) {
		case 0, 1:
			return variable
		case 2, 3:
			return g.temp(kind)
		}

		return value()
	}
	g.line(depth, "return %s, %s", pick("u", "a", g.pointer), pick("s", "b", g.secondValue))
}

func (g *leanMemGen) branch(depth, loops int, breakable bool) {
	g.line(depth, "if cond() {")
	g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	if g.r.IntN(2) == 0 {
		g.line(depth, "} else {")
		g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	}
	g.line(depth, "}")
}

func (g *leanMemGen) loop(depth, loops int) {
	g.line(depth, "for cond() {")
	g.block(depth+1, loops+1, true, 1+g.r.IntN(4))
	g.line(depth, "}")
}

// roundsLoop writes the loop of SplitRounds with values of its own, in a
// function that stores temporaries. The header has a φ-node of a temporary
// of each kind. The body copies the pointer one into x, may overwrite x,
// stores x into u, and on a branch of its own stores the other temporary
// into s. Two stores of different rounds
// then hold φ-nodes of two blocks, the join's and the header's. The loop
// that copies the second result into x instead is missed by the rule
// (proof/INVARIANTS.md, M13), so it is not written.
func (g *leanMemGen) roundsLoop(depth int) {
	a, b := g.rounds.IntN(g.temps), g.rounds.IntN(g.temps)
	pointers := []string{"nil", "&T{}", "f()", "p"}
	seconds := []string{g.badSecond(), g.goodSecond()}
	ptr := func() string { return pointers[g.rounds.IntN(len(pointers))] }
	sec := func() string { return seconds[g.rounds.IntN(len(seconds))] }
	g.line(depth, "a%d, b%d = %s, %s", a, b, ptr(), sec())
	g.line(depth, "for cond() {")
	g.line(depth+1, "x := a%d", a)
	g.line(depth+1, "if cond() {")
	g.line(depth+2, "x = %s", ptr())
	g.line(depth+1, "}")
	g.line(depth+1, "u = x")
	g.line(depth+1, "if cond() {")
	g.line(depth+2, "s = b%d", b)
	g.line(depth+1, "}")
	g.line(depth+1, "a%d, b%d = %s, %s", a, b, ptr(), sec())
	g.line(depth, "}")
}

func (g *leanMemGen) switchStmt(depth, loops int) {
	g.line(depth, "switch {")
	g.line(depth, "case cond():")
	g.block(depth+1, loops, true, 1+g.r.IntN(3))
	if g.r.IntN(3) == 0 {
		g.line(depth, "case cond():")
		g.block(depth+1, loops, true, 1+g.r.IntN(3))
	}
	g.line(depth, "default:")
	g.block(depth+1, loops, true, 1+g.r.IntN(3))
	g.line(depth, "}")
}

func (g *leanMemGen) pointer() string {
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

func (g *leanMemGen) secondValue() string {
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

func (g *leanMemGen) badSecond() string {
	if g.boolS {
		return "true"
	}

	return "nil"
}

func (g *leanMemGen) goodSecond() string {
	if g.boolS {
		return "false"
	}

	return "&E{}"
}

// leanMemFixedSource holds the programs of proof/Molint/Memory/Counter.lean,
// each as the Go function the theorem is about. The test holds the analyzer
// to what the theorem says the rule does.
const leanMemFixedSource = `// WholeLoad: a load judged whole in a pair with a φ-node.
func WholeLoad(c bool) (*T, bool) {
	var s bool
	defer func() { _ = s }()
	var x *T
	if c {
		x = nil
	} else {
		x = &T{}
		s = true
	}
	return x, s
}

// LaterBlock: WholeLoad with an if between the join and the return, so
// that the load is in a block that the φ-node's block dominates.
func LaterBlock(c bool) (*T, bool) {
	var s bool
	defer func() { _ = s }()
	var x *T
	if c {
		x = nil
	} else {
		x = &T{}
		s = true
	}
	if cond() {
		keep(x)
	}
	return x, s
}

// LoopLoads: two loads in a loop, and the return that reads them in the
// same iteration. The first iteration reads (&T{}, true) and every later one
// (nil, false), so no run returns the pair. Walking the load that comes
// first as the later one too would pair the nil of a later iteration with
// the true that the first iteration read.
func LoopLoads() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	s = true
	for {
		a := u
		b := s
		u = nil
		s = false
		if cond() {
			return a, b
		}
	}
}

// LoopLoad: a load in a loop, before the φ-node of the pointer, in a block
// that the φ-node's block does not dominate. The load reads the second
// result that the previous iteration left, on either branch, so a run
// returns the nil pointer of one iteration with the true of the branch
// before it. Reading the load along the edge of the φ-node would pair the
// nil edge with the store of its own branch, and miss it.
func LoopLoad() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	for {
		e := s
		var x *T
		if cond() {
			x = nil
			s = false
		} else {
			x = &T{}
			s = true
		}
		if cond() {
			return x, e
		}
	}
}

// LoopLoadU is LoopLoad with the pointer loaded and the second result a
// φ-node: the nil that the then branch left in the iteration before, and the
// true of the else branch.
func LoopLoadU() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	for {
		e := u
		var x bool
		if cond() {
			x = false
			u = nil
		} else {
			x = true
			u = &T{}
		}
		if cond() {
			return e, x
		}
	}
}

// BareEach: each load of a bare return judged on its own.
func BareEach(c bool) (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	if c {
		u = nil
	} else {
		s = true
	}
	return
}

// EarlyLoad: a load that does not see a store after it.
func EarlyLoad() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	s = true
	e := s
	s = false
	return u, e
}

// NoKill: a store kills the zero value before the load.
func NoKill() (*T, error) {
	var s error
	defer func() { _ = s }()
	s = &E{}
	return nil, s
}

// LoadCheck: a load that is checked nil, where every store brings an &T{}.
func LoadCheck() (*T, bool) {
	u := &T{}
	s := true
	defer func() { _, _ = u, s }()
	x := u
	if x == nil {
		return x, s
	}
	return &T{}, false
}

// LoadOperand: a φ-node takes a load as an operand.
func LoadOperand(c bool) (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	if c {
		u = nil
	} else {
		s = true
	}
	e := s
	var f bool
	if cond() {
		f = e
	}
	return u, f
}

// Restore: a store takes a load as its value.
func Restore(c bool) (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	if c {
		u = nil
	} else {
		s = true
	}
	e := s
	s = e
	return u, s
}

// StoreBack: a load of u stored back into u in a loop (issue #61). The
// stores that reach the load include the store-back, whose value is the load.
func StoreBack() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	s = true
	for cond() {
		x := u
		u = x
	}
	return
}

// StoreBackNil: the same, with u nil before the loop.
func StoreBackNil() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	s = true
	for cond() {
		x := u
		u = x
	}
	return
}

// StoredPhis: φ-nodes of two blocks stored into u and s (issue #65). x is a
// φ-node of the join after the loop, b of the loop header.
func StoredPhis(c bool) (u *T, s bool) {
	defer func() { _, _ = u, s }()
	x, b := &T{}, true
	for cond() {
		x, b = nil, false
	}
	if c {
		x = &T{}
	}
	u, s = x, b
	return
}

// PhiAfterStore: a φ-node is stored after a store that the φ-node is not
// paired along.
func PhiAfterStore(c bool) (u *T, s bool) {
	defer func() { _, _ = u, s }()
	var x *T
	if c {
		s = true
		x = &T{}
	} else {
		x = nil
	}
	u = x
	return u, s
}

// PhiChain: a φ-node that another φ-node takes, after a branch that
// stores. The pair (nil, bad) is found on two branches: the nil on the branch
// that stores a good error, the nil error on the other.
func PhiChain(c bool) (*T, error) {
	var s error
	defer func() { _ = s }()
	var x *T
	if c {
		s = &E{}
		x = nil
	} else {
		x = &T{}
	}
	var y *T
	if cond() {
		y = x
	} else {
		y = &T{}
	}
	return y, s
}

// SplitRounds: φ-nodes of two blocks stored in different rounds of a loop
// (split_alwaysLater_incomplete, split_reported). A run stores the true of
// the first round into s, and the nil of the second round into u.
func SplitRounds() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u, s = &T{}, false
	x0, e := &T{}, true
	for cond() {
		x := x0
		if cond() {
			x = &T{}
		}
		u = x
		if cond() {
			s = e
		}
		x0, e = nil, false
	}
	return
}

// LoopPhi: a loop that stores, and has a φ-node.
func LoopPhi() (u *T, s bool) {
	defer func() { _, _ = u, s }()
	u = &T{}
	b := true
	for cond() {
		if cond() {
			u = nil
			b = false
		}
	}
	return u, b
}
`
