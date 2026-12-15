//go:build leanmodel

// The generator of the differential test of the loads of a variable that SSA
// does not lift. It writes two families of functions over one pointer
// variable p: every function of the shape of the former spec
// spec/local_store.fsl, and random functions with any nesting of branches,
// loops and switches, and stores of nil, &T{}, a call's result, and a
// parameter.
//
//declscope:namespace leanLS
package internal

import (
	"fmt"
	"math/rand/v2"
	"strings"
)

// leanLSHeader is what each generated package declares. The one placeholder
// is the package name. keep takes the address of p, so that it escapes.
const leanLSHeader = `package %s

type T struct{}

func cond() bool { return true }

func f() *T { return &T{} }

func sink(*T) {}

func keep(**T) {}

func cleanup() {}

`

// leanLSFunc is one generated function.
type leanLSFunc struct {
	name string
	text string
}

// leanLSStyle is how a function keeps p in memory.
type leanLSStyle int

const (
	// leanLSNamed has a named result and a defer, so SSA keeps the result in
	// memory, and a return with no operands loads it after the deferred
	// calls ran.
	leanLSNamed leanLSStyle = iota
	// leanLSCaptured has a local that a function literal captures, or whose
	// address is taken, and `return p`, which loads it where it stands.
	leanLSCaptured
	numLeanLSStyles
)

// leanLSEscape is how the address of p is used, apart from its own loads and
// stores. It is the generator's intent. The test reads the escape from the
// real SSA, and fails when the intent and the SSA differ.
type leanLSEscape int

const (
	leanLSNoEscape leanLSEscape = iota
	leanLSLoadsOnly
	leanLSStoresInto
	leanLSAddrPassed
	numLeanLSEscapes
)

// leanLSWeights is how often the generator of a function picks each kind of
// statement and each operand. They differ from function to function, so that
// some functions are made of stores and others of branches.
type leanLSWeights struct {
	store, checked, load, branch, loop, sw, ret, brk, callLit, keepAddr int
	// nilV, litV, outV and paramV weight the operands: nil, &T{}, f(), q.
	nilV, litV, outV, paramV int
	// onP is how many branches test p itself.
	onP int
	// dead is how many checked stores test an &T{} for nil, a check no run
	// passes.
	dead int
}

func leanLSDraw(r *rand.Rand) leanLSWeights {
	return leanLSWeights{
		store:    20 + r.IntN(30),
		checked:  r.IntN(8),
		load:     r.IntN(6),
		branch:   10 + r.IntN(30),
		loop:     r.IntN(20),
		sw:       r.IntN(12),
		ret:      r.IntN(8),
		brk:      r.IntN(10),
		callLit:  r.IntN(6),
		keepAddr: r.IntN(5),
		nilV:     1 + r.IntN(5),
		litV:     1 + r.IntN(5),
		outV:     1 + r.IntN(4),
		paramV:   r.IntN(3),
		onP:      r.IntN(4),
		dead:     r.IntN(2) * r.IntN(3),
	}
}

// leanLSGen writes the body of one function.
type leanLSGen struct {
	r      *rand.Rand
	w      leanLSWeights
	style  leanLSStyle
	esc    leanLSEscape
	budget int
	// lit is true when the function has a literal named lit that the body
	// may call.
	lit bool
	sb  strings.Builder
}

// leanLSGenerate returns n random functions named LSR0, LSR1 and so on, from
// the seed.
func leanLSGenerate(seed uint64, n int) []leanLSFunc {
	r := rand.New(rand.NewPCG(seed, 0x6a09e667f3bcc908))
	funcs := make([]leanLSFunc, n)
	for i := range funcs {
		g := &leanLSGen{
			r:      r,
			w:      leanLSDraw(r),
			style:  leanLSStyle(r.IntN(int(numLeanLSStyles))),
			esc:    leanLSEscape(r.IntN(int(numLeanLSEscapes))),
			budget: 3 + r.IntN(24),
		}
		if g.style == leanLSCaptured && g.esc == leanLSNoEscape {
			// A local that nothing captures and nothing takes the address
			// of is lifted, so it has no loads.
			g.esc = leanLSLoadsOnly
		}
		name := fmt.Sprintf("LSR%d", i)
		funcs[i] = leanLSFunc{name: name, text: g.function(name)}
	}

	return funcs
}

func (g *leanLSGen) line(depth int, format string, args ...any) {
	g.sb.WriteString(strings.Repeat("\t", depth))
	fmt.Fprintf(&g.sb, format, args...)
	g.sb.WriteByte('\n')
}

func (g *leanLSGen) function(name string) string {
	if g.style == leanLSNamed {
		fmt.Fprintf(&g.sb, "func %s(q *T) (p *T) {\n", name)
	} else {
		fmt.Fprintf(&g.sb, "func %s(q *T) *T {\n", name)
		if g.r.IntN(2) == 0 {
			g.line(1, "var p *T = %s", g.value())
		} else {
			g.line(1, "var p *T")
		}
	}
	g.prelude()
	if g.style == leanLSNamed && g.r.IntN(2) == 0 {
		g.line(1, "p = %s", g.value())
	}
	if !g.block(1, 0, false, 2+g.r.IntN(5)) {
		g.ret(1)
	}
	g.sb.WriteString("}\n")

	return g.sb.String()
}

// prelude writes what puts p in memory and how its address is used.
func (g *leanLSGen) prelude() {
	switch g.style {
	case leanLSNamed:
		switch g.esc {
		case leanLSNoEscape, leanLSAddrPassed:
			g.line(1, "defer cleanup()")
		case leanLSLoadsOnly:
			g.line(1, "defer func() { %s }()", g.loadBody())
		case leanLSStoresInto:
			g.line(1, "defer func() { %s }()", g.storeBody())
		}
	default:
		switch g.esc {
		case leanLSLoadsOnly:
			g.line(1, "lit := func() { %s }", g.loadBody())
			g.line(1, "_ = lit")
			g.lit = true
		case leanLSStoresInto:
			g.line(1, "lit := func() { %s }", g.storeBody())
			g.line(1, "_ = lit")
			g.lit = true
		case leanLSAddrPassed:
			g.line(1, "keep(&p)")
		}
	}
	if g.esc == leanLSAddrPassed && g.style == leanLSNamed {
		g.line(1, "keep(&p)")
	}
}

// loadBody is a literal body that only reads p.
func (g *leanLSGen) loadBody() string {
	switch g.r.IntN(3) {
	case 0:
		return "sink(p)"
	case 1:
		return "if p != nil { sink(p) }"
	}

	return "_ = p == nil"
}

// storeBody is a literal body that stores into p, with or without a check of
// p first. It never reads the parameter: a parameter that a literal captures
// is kept in memory too, and a store of it is then a load of another
// variable, which the model leaves out.
func (g *leanLSGen) storeBody() string {
	v := g.value()
	if v == "q" {
		v = "f()"
	}
	switch g.r.IntN(4) {
	case 0:
		return fmt.Sprintf("if p == nil { p = %s }", v)
	case 1:
		return fmt.Sprintf("if p != nil { p = %s }", v)
	}

	return fmt.Sprintf("p = %s", v)
}

// ret writes a return: bare when the result is named, and `return p` when it
// is a local. A return with operands is judged on the value it stores, which
// is not a load.
func (g *leanLSGen) ret(depth int) {
	if g.style == leanLSNamed {
		g.line(depth, "return")
	} else {
		g.line(depth, "return p")
	}
}

// block writes up to n statements, and reports whether the last one ends the
// block. loops is how many loops enclose it.
func (g *leanLSGen) block(depth, loops int, breakable bool, n int) bool {
	for range n {
		if g.stmt(depth, loops, breakable) {
			return true
		}
	}

	return false
}

// leanLSOption is one kind of statement, with how often it is picked.
type leanLSOption struct {
	weight int
	emit   func() bool
}

func (g *leanLSGen) stmt(depth, loops int, breakable bool) bool {
	g.budget--
	w := g.w
	options := []leanLSOption{
		{w.store, func() bool { g.storeStmt(depth); return false }},
		{w.checked, func() bool { g.checkedStore(depth); return false }},
		{w.load, func() bool { g.line(depth, "sink(p)"); return false }},
		{w.ret, func() bool { g.ret(depth); return true }},
	}
	if g.esc == leanLSAddrPassed {
		options = append(options, leanLSOption{w.keepAddr, func() bool { g.line(depth, "keep(&p)"); return false }})
	}
	if g.lit {
		options = append(options, leanLSOption{w.callLit, func() bool { g.line(depth, "lit()"); return false }})
	}
	if g.esc == leanLSStoresInto && g.style == leanLSNamed {
		options = append(options, leanLSOption{w.callLit, func() bool {
			g.line(depth, "func() { %s }()", g.storeBody())
			return false
		}})
	}
	if g.budget > 0 && depth <= leanMaxDepth {
		options = append(options,
			leanLSOption{w.branch, func() bool { g.branch(depth, loops, breakable); return false }},
			leanLSOption{w.loop, func() bool { g.loop(depth, loops); return false }},
			leanLSOption{w.sw, func() bool { g.switchStmt(depth, loops); return false }},
			leanLSOption{w.onP, func() bool { g.branchOnP(depth, loops, breakable); return false }},
		)
	}
	if breakable {
		options = append(options, leanLSOption{w.brk, func() bool { g.line(depth, "break"); return true }})
	}
	total := 0
	for _, o := range options {
		total += o.weight
	}
	if total == 0 {
		g.line(depth, "p = nil")

		return false
	}
	roll := g.r.IntN(total)
	for _, o := range options {
		if roll < o.weight {
			return o.emit()
		}
		roll -= o.weight
	}

	panic("unreachable: the roll is below the total")
}

func (g *leanLSGen) storeStmt(depth int) {
	if g.r.IntN(15) == 0 {
		g.line(depth, "_ = cond()")

		return
	}
	g.line(depth, "p = %s", g.value())
}

// checkedStore writes a store of a value that a check on it guards: a
// parameter or a call's result checked nil or non-nil, or, as a dead check,
// an &T{} checked nil.
func (g *leanLSGen) checkedStore(depth int) {
	if g.w.dead > 0 && g.r.IntN(g.w.dead+2) == 0 {
		g.line(depth, "if r := (&T{}); r == nil {")
		g.line(depth+1, "p = r")
		g.line(depth, "}")

		return
	}
	cmp := "=="
	if g.r.IntN(2) == 0 {
		cmp = "!="
	}
	if g.r.IntN(2) == 0 {
		g.line(depth, "if q %s nil {", cmp)
		g.line(depth+1, "p = q")
		g.line(depth, "}")

		return
	}
	g.line(depth, "if r := f(); r %s nil {", cmp)
	g.line(depth+1, "p = r")
	g.line(depth, "}")
}

// value is an operand for p. Each call is a new value.
func (g *leanLSGen) value() string {
	w := g.w
	if w.nilV+w.litV+w.outV+w.paramV == 0 {
		return "nil"
	}
	roll := g.r.IntN(w.nilV + w.litV + w.outV + w.paramV)
	switch {
	case roll < w.nilV:
		return "nil"
	case roll < w.nilV+w.litV:
		return "&T{}"
	case roll < w.nilV+w.litV+w.outV:
		return "f()"
	}

	return "q"
}

func (g *leanLSGen) branch(depth, loops int, breakable bool) {
	g.line(depth, "if cond() {")
	g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	if g.r.IntN(2) == 0 {
		g.line(depth, "} else {")
		g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	}
	g.line(depth, "}")
}

// branchOnP writes a branch on p. The check is on a load of p, which the
// rule does not carry to a later load (design/rules.md, Gaps).
func (g *leanLSGen) branchOnP(depth, loops int, breakable bool) {
	cmp := "=="
	if g.r.IntN(2) == 0 {
		cmp = "!="
	}
	g.line(depth, "if p %s nil {", cmp)
	g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	if g.r.IntN(2) == 0 {
		g.line(depth, "} else {")
		g.block(depth+1, loops, breakable, 1+g.r.IntN(3))
	}
	g.line(depth, "}")
}

func (g *leanLSGen) loop(depth, loops int) {
	g.line(depth, "for cond() {")
	g.block(depth+1, loops+1, true, 1+g.r.IntN(4))
	g.line(depth, "}")
}

func (g *leanLSGen) switchStmt(depth, loops int) {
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

// leanLSSpecStores are the stores of the spec shape, in the order of the
// former enum: no store, nil, &T{}, and a call's result.
var leanLSSpecStores = []string{"", "p = nil", "p = &T{}", "p = f()"}

// leanLSSpecEscapes are the ways the spec shape uses the address of p.
// deferred is true when the code that holds the address runs at the return.
type leanLSSpecEscape struct {
	kind     leanLSEscape
	deferred bool
}

var leanLSSpecEscapeList = []leanLSSpecEscape{
	{leanLSNoEscape, false},
	{leanLSLoadsOnly, false}, {leanLSLoadsOnly, true},
	{leanLSStoresInto, false}, {leanLSStoresInto, true},
	{leanLSAddrPassed, false}, {leanLSAddrPassed, true},
}

// leanLSSpecProg is one program of the spec shape: an entry store, three arms
// of a switch that each store or keep, an optional loop around the switch, an
// escape point, a later store, and a bare return that loads p.
type leanLSSpecProg struct {
	entry  int
	arms   [3]int
	looped bool
	esc    leanLSSpecEscape
	later  int
}

// leanLSSpecAll lists every program of the shape: 4 entry stores, 4^3 arms,
// with and without the loop, 4 later stores, and 7 escapes.
func leanLSSpecAll() []leanLSSpecProg {
	var out []leanLSSpecProg
	for entry := range len(leanLSSpecStores) {
		for a := range 64 {
			for _, looped := range []bool{false, true} {
				for later := range len(leanLSSpecStores) {
					for _, esc := range leanLSSpecEscapeList {
						out = append(out, leanLSSpecProg{
							entry: entry, arms: [3]int{a % 4, a / 4 % 4, a / 16}, looped: looped,
							esc: esc, later: later,
						})
					}
				}
			}
		}
	}

	return out
}

// text writes the program as the function of its name, with a named result.
func (s leanLSSpecProg) text(name string) string {
	var sb strings.Builder
	line := func(depth int, format string, args ...any) {
		sb.WriteString(strings.Repeat("\t", depth))
		fmt.Fprintf(&sb, format, args...)
		sb.WriteByte('\n')
	}
	fmt.Fprintf(&sb, "func %s(q *T) (p *T) {\n", name)
	switch {
	case s.esc.kind == leanLSLoadsOnly && s.esc.deferred:
		line(1, "defer func() { sink(p) }()")
	case s.esc.kind == leanLSStoresInto && s.esc.deferred:
		line(1, "defer func() { p = &T{} }()")
	case s.esc.kind == leanLSAddrPassed && s.esc.deferred:
		line(1, "defer keep(&p)")
	default:
		line(1, "defer cleanup()")
	}
	if st := leanLSSpecStores[s.entry]; st != "" {
		line(1, "%s", st)
	}
	depth := 1
	if s.looped {
		line(1, "for cond() {")
		depth = 2
	}
	line(depth, "switch {")
	line(depth, "case cond():")
	if st := leanLSSpecStores[s.arms[0]]; st != "" {
		line(depth+1, "%s", st)
	}
	line(depth, "case cond():")
	if st := leanLSSpecStores[s.arms[1]]; st != "" {
		line(depth+1, "%s", st)
	}
	line(depth, "default:")
	if st := leanLSSpecStores[s.arms[2]]; st != "" {
		line(depth+1, "%s", st)
	}
	line(depth, "}")
	if s.looped {
		line(1, "}")
	}
	if !s.esc.deferred {
		switch s.esc.kind {
		case leanLSLoadsOnly:
			line(1, "func() { sink(p) }()")
		case leanLSStoresInto:
			line(1, "func() { p = &T{} }()")
		case leanLSAddrPassed:
			line(1, "keep(&p)")
		}
	}
	if st := leanLSSpecStores[s.later]; st != "" {
		line(1, "%s", st)
	}
	line(1, "return")
	sb.WriteString("}\n")

	return sb.String()
}

// leanLSFixedSource holds the programs of proof/Molint/LocalStore/Counter.lean
// and Witness.lean, each as the Go function the theorem is about, with what
// the analyzer must say. The test holds the analyzer to what the theorem says
// the rule does.
var leanLSFixed = []struct {
	name     string
	text     string
	reported bool
}{
	// escape_unsound: the literal stores into p, so p is not followed.
	{"EscapeUnsound", `func EscapeUnsound() (p *T) {
	p = nil
	defer func() {
		if p == nil {
			p = &T{}
		}
	}()
	return
}
`, false},
	// escape_unsound, with the address passed to a call.
	{"EscapeAddress", `func EscapeAddress() (p *T) {
	defer cleanup()
	p = nil
	keep(&p)
	return
}
`, false},
	// escaped_nil_missed: the literal stores nil after &T{}.
	{"EscapedNilMissed", `func EscapedNilMissed() (p *T) {
	p = &T{}
	defer func() { p = nil }()
	return
}
`, false},
	// last_store_incomplete: the last store in the text is &T{}.
	{"LastStore", `func LastStore(a, b bool) (p *T) {
	defer cleanup()
	if a {
		p = nil
	} else if b {
		p = &T{}
	} else {
		p = &T{}
	}
	return
}
`, true},
	// last_keep_incomplete: the last arm stores nothing.
	{"LastKeep", `func LastKeep(a, b bool) (p *T) {
	defer cleanup()
	if a {
		p = &T{}
	} else if b {
	}
	return
}
`, true},
	// dead_check_unsound: an &T{} checked nil is reported.
	{"DeadCheck", `func DeadCheck() (p *T) {
	defer cleanup()
	if r := (&T{}); r == nil {
		p = r
	}
	return
}
`, true},
	// load_only_capture_followed.
	{"LoadOnlyCapture", `func LoadOnlyCapture(c bool, x *T) (p *T) {
	defer func() { sink(p) }()
	if c {
		p = x
	}
	return
}
`, true},
	// arms_kill_entry.
	{"ArmsKillEntry", `func ArmsKillEntry() (p *T) {
	defer cleanup()
	switch {
	case cond():
		p = &T{}
	case cond():
		p = &T{}
	default:
		p = &T{}
	}
	return
}
`, false},
	// loop_lets_entry_reach.
	{"LoopLetsEntryReach", `func LoopLetsEntryReach() (p *T) {
	defer cleanup()
	for cond() {
		switch {
		case cond():
			p = &T{}
		case cond():
			p = &T{}
		default:
			p = &T{}
		}
	}
	return
}
`, true},
	// overwrite_before_load.
	{"OverwriteBeforeLoad", `func OverwriteBeforeLoad() (p *T) {
	defer func() { sink(p) }()
	for cond() {
		p = nil
	}
	p = &T{}
	return
}
`, false},
	// reports_cause, a value from outside checked nil.
	{"OutsideCheckedNil", `func OutsideCheckedNil(q *T) (p *T) {
	defer cleanup()
	p = &T{}
	if q == nil {
		p = q
	}
	return
}
`, true},
}
