//go:build leanmodel

// The generator of the differential test of result-zero after the address
// escapes. It writes functions of one shape: a variable `r` of type
// mo.Result[int], statements that escape its address, store into it, run
// code or branch, and a read. Each family varies what the rule branches on.
//
//declscope:namespace leanEsc
package internal

import (
	"fmt"
	"maps"
	"math/rand/v2"
	"slices"
	"strings"
)

// leanEscHeader is what each generated package declares. The one placeholder
// is the package name.
const leanEscHeader = `package %s

import (
	"errors"

	"github.com/samber/mo"
)

type T struct{ N int }

type holderT struct {
	p *mo.Result[int]
	f func()
}

var holder holderT

// shared is a Result that no analysis sees into, to be stored without a call.
var shared mo.Result[int]

// last keeps the address that a loop with no condition carries over.
var last *mo.Result[int]

var errX = errors.New("x")

func sink(*mo.Result[int])    {}
func fill()                   {}
func consume(mo.Result[int])  {}
func compute() mo.Result[int] { return mo.Ok(1) }

`

// leanEscParams is the parameter list of each generated function.
const leanEscParams = "c bool, n0 int, xs []int, t T, ch chan int"

// leanEscSteps is the source of each kind of statement. A kind is what the
// rule tells apart, or something it must not tell apart from another.
var leanEscSteps = map[string]string{
	// Clean: no code runs, and r is not written.
	"plain":       "n++",
	"field":       "n = t.N",
	"len":         "n = len(xs)",
	"append":      "xs = append(xs, n)",
	"mapop":       "m[n] = n\n_ = m[n]",
	"hold":        "holder.p = &r",
	"holdClosure": "holder.f = func() { r = mo.Ok(1) }",
	"loadClosure": "holder.f = func() { consume(r) }",
	"readDead":    "{\nc := r\n_ = c\n}",
	// A read, then a call that takes the value.
	"read":     "consume(r)",
	"readCopy": "{\nc := r\nconsume(c)\n}",
	// Code that may run.
	"call":    "fill()",
	"go":      "go fill()",
	"defer":   "defer fill()",
	"send":    "ch <- n",
	"recv":    "<-ch",
	"select":  "select {\ncase <-ch:\ndefault:\n}",
	"close":   "close(ch)",
	"println": "println(n)",
	"through": "*holder.p = shared",
	// A use of &r that runs code.
	"pass":      "sink(&r)",
	"goPass":    "go sink(&r)",
	"deferPass": "defer sink(&r)",
	// A store into r.
	"storeZero": "r = mo.Result[int]{}",
	"storeOk":   "r = mo.Ok(1)",
	"storeErr":  "r = mo.Err[int](errX)",
	"storeCall": "r = compute()",
	"copyBack":  "{\nx := r\nr = x\n}",
}

// leanEscStarHeader is what each package of the oracle declares, in place of
// leanEscHeader: the code that holds the address of r. Once the address is
// out (holder.p or holder.f is set), code that runs may write r with the zero
// or another value, or leave it, which is a choice that counts against the
// budget. Every call that the model reads as code that runs (fill, consume,
// sink, and the constructors of the results that are stored) goes through it.
const leanEscStarHeader = `package %s

import (
	"errors"

	"github.com/samber/mo"

	"oracle/rt"
)

type T struct{ N int }

type holderT struct {
	p *mo.Result[int]
	f func()
}

var holder holderT

// last keeps the address that a loop with no condition carries over. No code
// writes through it.
var last *mo.Result[int]

// holderVal is what the code that holds the address writes next.
var holderVal mo.Result[int]

var errX = errors.New("x")

// out is whether the address of r is out.
func out() bool { return holder.p != nil || holder.f != nil }

// alloc is the allocation of r: nothing holds its address yet.
func alloc() {
	holder = holderT{}
	rt.Alloc()
}

// act is what code that runs may do to r: nothing, or write the zero or
// another value through the address, once it is out.
func act() {
	if !out() {
		rt.Tick()

		return
	}
	if !rt.Cond() {
		return
	}
	holderVal = mo.Result[int]{}
	if rt.In(rt.Ctl) {
		holderVal = mo.Ok(1)
	}
	if holder.p != nil {
		*holder.p = holderVal
	}
	if holder.f != nil {
		holder.f()
	}
	rt.Wrote()
}

func run() {
	rt.Code()
	act()
}

func fill()                   { run() }
func consume(mo.Result[int])  { run() }
func compute() mo.Result[int] { run(); return mo.Ok(1) }
func okR() mo.Result[int]     { run(); return mo.Ok(1) }
func errR() mo.Result[int]    { run(); return mo.Err[int](errX) }

func sink(p *mo.Result[int]) {
	holder.p = p
	run()
}

`

// leanEscStarSteps is what the oracle runs for each kind of statement, on the
// same lines as the source. Each line that runs code makes it a call of the
// holder, a read goes through rt.Seen, and a store tells rt.Store whether
// the address was out. The code is the model's hypothesis made real: after a
// load that is only read, a closure that does not write r leaves the holder
// as it was.
var leanEscStarSteps = map[string]string{
	"plain":       "n++",
	"field":       "n = t.N",
	"len":         "n = len(xs)",
	"append":      "xs = append(xs, n)",
	"mapop":       "m[n] = n\n_ = m[n]",
	"hold":        "holder.p = &r",
	"holdClosure": "holder.f = func() { r = holderVal }",
	"loadClosure": "_ = func() { consume(r) }",
	"readDead":    "{\nc := rt.Seen(r)\n_ = c\n}",
	"read":        "consume(rt.Seen(r))",
	"readCopy":    "{\nc := rt.Seen(r)\nconsume(c)\n}",
	"call":        "fill()",
	"go":          "fill()",
	"defer":       "fill()",
	"send":        "fill()",
	"recv":        "fill()",
	"select":      "fill()\n\n\n",
	"close":       "fill()",
	"println":     "fill()",
	"through":     "fill()",
	"pass":        "sink(&r)",
	"goPass":      "sink(&r)",
	"deferPass":   "sink(&r)",
	"storeZero":   "r = mo.Result[int]{}; rt.Store(out())",
	"storeOk":     "r = okR(); rt.Store(out())",
	"storeErr":    "r = errR(); rt.Store(out())",
	"storeCall":   "r = compute(); rt.Store(out())",
	"copyBack":    "{\nx := r\nr = x\n}",
}

var leanEscStar = leanEscStyle{
	steps: leanEscStarSteps, cond: "rt.Cond()", loop: "rt.Cond() && i >= 0",
	switchHead: "switch {", cases: [2]string{"case rt.Cond():", "case rt.Cond():"},
	ret:   func(r string) string { return "rt.Seen(" + r + ")" },
	alloc: "; alloc()", consume: "consume(rt.Seen(r))", bare: "rt.Seen(r); return",
}

// leanEscClean lists the kinds with no code, no write to r, and nothing that
// ends a path: a store before one of them still reaches a read after it.
var leanEscClean = map[string]bool{
	"plain": true, "field": true, "len": true, "append": true, "mapop": true,
	"hold": true, "holdClosure": true, "loadClosure": true, "readDead": true,
	"read": true, "readCopy": true,
}

// leanEscEscapes lists the kinds that use the address as an escape.
var leanEscEscapes = map[string]bool{
	"hold": true, "holdClosure": true, "pass": true, "goPass": true, "deferPass": true,
}

// leanEscNode is a statement: a kind from leanEscSteps, or a branch or a
// loop with the statements of each arm.
type leanEscNode struct {
	step string
	// kind is "", or one of "if", "ifelse", "for", "switch", "break",
	// "continue", "retif".
	kind string
	body [][]leanEscNode
}

// leanEscFunc is one generated function.
type leanEscFunc struct {
	name   string
	family string
	text   string
	// star is what the oracle runs in place of text: the same lines, with
	// each branch a choice and each call a holder. Empty for a function the
	// oracle does not run.
	star string
	// kinds holds each step kind the function uses.
	kinds map[string]bool
	// wf is whether the Lean model must call the program well formed.
	wf bool
	// first is the expectation of the first store: nil for none, and
	// otherwise whether the rule must report it. It comes from the design,
	// not from the rule.
	first *bool
}

func leanEscBool(b bool) *bool { return &b }

// leanEscStyle is how a function is written: the text of each kind of
// statement, and the condition of each branch. The analyzer reads the source
// style, and the oracle runs the star style (oracle_resultzero_escape_lean_test.go).
type leanEscStyle struct {
	steps map[string]string
	// cond is a branch on c, loop the condition of the loop that counts to
	// n0, and cases the three tags of a switch on n0.
	cond, loop string
	switchHead string
	cases      [2]string
	// ret is the value of a return of r, alloc what a declaration of r is
	// followed by, consume the read at the end of a loop's body, and bare a
	// return with no operands.
	ret                  func(string) string
	alloc, consume, bare string
}

var leanEscSource = leanEscStyle{
	steps: leanEscSteps, cond: "c", loop: "i < n0",
	switchHead: "switch n0 {", cases: [2]string{"case 0:", "case 1:"},
	ret: func(r string) string { return r }, consume: "consume(r)", bare: "return",
}

func (n leanEscNode) render(sb *strings.Builder, kinds map[string]bool, sty *leanEscStyle) {
	if n.kind == "" {
		kinds[n.step] = true
		sb.WriteString(sty.steps[n.step])
		sb.WriteByte('\n')

		return
	}
	arm := func(i int) {
		for _, k := range n.body[i] {
			k.render(sb, kinds, sty)
		}
	}
	switch n.kind {
	case "if":
		fmt.Fprintf(sb, "if %s {\n", sty.cond)
		arm(0)
		sb.WriteString("}\n")
	case "ifelse":
		fmt.Fprintf(sb, "if %s {\n", sty.cond)
		arm(0)
		sb.WriteString("} else {\n")
		arm(1)
		sb.WriteString("}\n")
	case "for":
		fmt.Fprintf(sb, "for i := 0; %s; i++ {\n", sty.loop)
		arm(0)
		sb.WriteString("}\n")
	case "switch":
		sb.WriteString(sty.switchHead + "\n" + sty.cases[0] + "\n")
		arm(0)
		sb.WriteString(sty.cases[1] + "\n")
		arm(1)
		sb.WriteString("default:\n")
		arm(2)
		sb.WriteString("}\n")
	case "break":
		fmt.Fprintf(sb, "if %s {\nbreak\n}\n", sty.cond)
	case "continue":
		// The plain statement keeps the branch: with both arms empty, SSA
		// leaves no branch for the model to have.
		fmt.Fprintf(sb, "if %s {\nn++\ncontinue\n}\n", sty.cond)
	case "retif":
		fmt.Fprintf(sb, "if %s {\nreturn %s\n}\n", sty.cond, sty.ret("r"))
	}
}

func leanEscStep(name string) leanEscNode { return leanEscNode{step: name} }

func leanEscList(names ...string) []leanEscNode {
	out := make([]leanEscNode, len(names))
	for i, n := range names {
		out[i] = leanEscStep(n)
	}

	return out
}

// leanEscDraw lists the kinds a random statement is drawn from, with the
// weight of each.
var leanEscDraw = []struct {
	name   string
	weight int
}{
	{"plain", 2}, {"field", 1}, {"len", 1}, {"append", 1}, {"mapop", 1},
	{"hold", 3}, {"holdClosure", 2}, {"loadClosure", 1}, {"readDead", 2},
	{"read", 2}, {"readCopy", 1},
	{"call", 3}, {"go", 1}, {"defer", 1}, {"send", 1}, {"recv", 1}, {"select", 1},
	{"close", 1}, {"println", 1}, {"through", 1},
	{"pass", 3}, {"goPass", 1}, {"deferPass", 1},
	{"storeZero", 5}, {"storeOk", 2}, {"storeErr", 1}, {"storeCall", 1}, {"copyBack", 1},
}

func leanEscDrawStep(rng *rand.Rand) string {
	total := 0
	for _, d := range leanEscDraw {
		total += d.weight
	}
	x := rng.IntN(total)
	for _, d := range leanEscDraw {
		if x < d.weight {
			return d.name
		}
		x -= d.weight
	}

	return "plain"
}

// leanEscRandom draws a list of statements. Branches and loops nest to depth.
func leanEscRandom(rng *rand.Rand, depth int, inLoop bool) []leanEscNode {
	n := 1 + rng.IntN(4)
	if depth == 0 {
		n = 1 + rng.IntN(3)
	}
	var out []leanEscNode
	for range n {
		x := rng.IntN(20)
		switch {
		case x < 12 || depth >= 3:
			out = append(out, leanEscStep(leanEscDrawStep(rng)))
		case x < 14:
			out = append(out, leanEscNode{kind: "if", body: [][]leanEscNode{leanEscRandom(rng, depth+1, inLoop)}})
		case x < 16:
			out = append(out, leanEscNode{kind: "ifelse", body: [][]leanEscNode{
				leanEscRandom(rng, depth+1, inLoop), leanEscRandom(rng, depth+1, inLoop),
			}})
		case x < 18:
			out = append(out, leanEscNode{kind: "for", body: [][]leanEscNode{leanEscRandom(rng, depth+1, true)}})
		case x < 19 && depth < 2:
			out = append(out, leanEscNode{kind: "switch", body: [][]leanEscNode{
				leanEscRandom(rng, depth+1, inLoop), leanEscRandom(rng, depth+1, inLoop),
				leanEscRandom(rng, depth+1, inLoop),
			}})
		case inLoop:
			kind := "break"
			if rng.IntN(2) == 0 {
				kind = "continue"
			}
			out = append(out, leanEscNode{kind: kind})
		default:
			out = append(out, leanEscNode{kind: "retif"})
		}
	}

	return out
}

// leanEscWalk calls f on each statement of the list, and of the arms in it.
func leanEscWalk(nodes []leanEscNode, f func(leanEscNode)) {
	for _, n := range nodes {
		f(n)
		for _, arm := range n.body {
			leanEscWalk(arm, f)
		}
	}
}

// leanEscHas reports whether some statement of the list satisfies ok.
func leanEscHas(nodes []leanEscNode, ok func(leanEscNode) bool) bool {
	found := false
	leanEscWalk(nodes, func(n leanEscNode) { found = found || ok(n) })

	return found
}

func leanEscIsStep(names map[string]bool) func(leanEscNode) bool {
	return func(n leanEscNode) bool { return n.kind == "" && names[n.step] }
}

// leanEscFuncText writes one function, in the style of the source and of the
// oracle. In the plain shape `r` is declared at the top and the function
// returns it. When named, `r` is the result. When inLoop, the body is the body
// of a loop that declares `r` itself.
func leanEscFuncText(name string, body []leanEscNode, named, inLoop bool, ret string) (text, star string, kinds map[string]bool) {
	return leanEscLoopText(name, body, named, inLoop, false, ret)
}

// leanEscLoopText is leanEscFuncText, and when bare is set the loop has no
// condition and carries &r into the next round. go/ssa then puts the φ-node
// of prev in the block that declares r, before r is made: an escape that
// comes before the allocation in its own block (issue #62).
func leanEscLoopText(name string, body []leanEscNode, named, inLoop, bare bool, ret string) (text, star string, kinds map[string]bool) {
	kinds = make(map[string]bool)
	text = leanEscWrite(&leanEscSource, name, body, named, inLoop, bare, ret, kinds)
	star = leanEscWrite(&leanEscStar, name, body, named, inLoop, bare, ret, make(map[string]bool))

	return text, star, kinds
}

func leanEscWrite(sty *leanEscStyle, name string, body []leanEscNode, named, inLoop, bare bool, ret string, kinds map[string]bool) string {
	var inner strings.Builder
	for _, n := range body {
		n.render(&inner, kinds, sty)
	}
	var sb strings.Builder
	switch {
	case inLoop:
		fmt.Fprintf(&sb, "func %s(%s) {\n", name, leanEscParams)
	case named:
		fmt.Fprintf(&sb, "func %s(%s) (r mo.Result[int]) {\n", name, leanEscParams)
	default:
		fmt.Fprintf(&sb, "func %s(%s) mo.Result[int] {\n", name, leanEscParams)
	}
	if named {
		// The result is there from the first instruction.
		sb.WriteString("n := n0" + sty.alloc + "\n")
	} else {
		sb.WriteString("n := n0\n")
	}
	sb.WriteString("_ = n\nm := map[int]int{}\n_ = m\n")
	switch {
	case inLoop && bare:
		fmt.Fprintf(&sb, "var prev *mo.Result[int]\nfor {\nvar r mo.Result[int]%s\nlast = prev\n", sty.alloc)
		sb.WriteString(inner.String())
		fmt.Fprintf(&sb, "%s\nprev = &r\nif !%s {\nbreak\n}\n}\n", sty.consume, sty.cond)
	case inLoop:
		fmt.Fprintf(&sb, "for i := 0; %s; i++ {\nvar r mo.Result[int]%s\n", sty.loop, sty.alloc)
		sb.WriteString(inner.String())
		sb.WriteString(sty.consume + "\n}\n")
	case named:
		sb.WriteString(inner.String())
		if ret == "return" {
			sb.WriteString(sty.bare + "\n")
		} else {
			sb.WriteString("return " + sty.ret("r") + "\n")
		}
	default:
		sb.WriteString("var r mo.Result[int]" + sty.alloc + "\n")
		sb.WriteString(inner.String())
		sb.WriteString("return " + sty.ret("r") + "\n")
	}
	sb.WriteString("}\n")

	return sb.String()
}

// leanEscSpec is the shape of the former spec: an escape E, a store S, two
// arms, and one more step. Every combination of the kinds below.
func leanEscSpec() []leanEscFunc {
	escapes := []string{"", "hold", "pass", "holdClosure"}
	stores := []string{"storeZero", "storeOk"}
	steps := []string{"plain", "call", "storeOk", "storeZero", "hold", "pass", "recv"}
	var out []leanEscFunc
	for _, e := range escapes {
		for _, s := range stores {
			for _, a0 := range steps {
				for _, a1 := range steps {
					for _, l := range steps {
						var body []leanEscNode
						if e != "" {
							body = append(body, leanEscStep(e))
						}
						body = append(body, leanEscStep(s), leanEscNode{kind: "ifelse", body: [][]leanEscNode{
							{leanEscStep(a0)}, {leanEscStep(a1)},
						}}, leanEscStep(l))
						name := fmt.Sprintf("RZ%d", len(out))
						text, star, kinds := leanEscFuncText(name, body, false, false, "")
						out = append(out, leanEscFunc{name: name, family: "spec", text: text, star: star, kinds: kinds, wf: true})
					}
				}
			}
		}
	}

	return out
}

// leanEscKinds is every kind between a store and a read, once each, behind
// each way to escape, with what the design says of it.
func leanEscKinds() []leanEscFunc {
	var out []leanEscFunc
	for _, e := range []string{"hold", "pass", "holdClosure"} {
		for _, k := range slices.Sorted(maps.Keys(leanEscSteps)) {
			body := leanEscList(e, "storeZero", k)
			name := fmt.Sprintf("RZ%d", len(out))
			text, star, kinds := leanEscFuncText(name, body, false, false, "")
			out = append(out, leanEscFunc{
				name: name, family: "kind", text: text, star: star, kinds: kinds, wf: true,
				first: leanEscBool(leanEscClean[k]),
			})
		}
	}

	return out
}

// leanEscShapes is the escape against the store, in the places the design
// lists: after the store, on one path, and in a loop.
func leanEscShapes() []leanEscFunc {
	var out []leanEscFunc
	add := func(body []leanEscNode, first bool) {
		name := fmt.Sprintf("RZ%d", len(out))
		text, star, kinds := leanEscFuncText(name, body, false, false, "")
		out = append(out, leanEscFunc{
			name: name, family: "shape", text: text, star: star, kinds: kinds, wf: true, first: leanEscBool(first),
		})
	}
	loop := func(arm ...string) leanEscNode {
		return leanEscNode{kind: "for", body: [][]leanEscNode{leanEscList(arm...)}}
	}
	for _, e := range []string{"hold", "pass", "holdClosure", "goPass", "deferPass"} {
		// The store comes before the escape: not reported.
		add(leanEscList("storeZero", e), false)
		add(leanEscList("storeZero", e, "readDead"), false)
		// The escape on one path before the store: reported. What the escape
		// ran does not matter, since the store comes after it.
		add([]leanEscNode{{kind: "if", body: [][]leanEscNode{leanEscList(e)}}, leanEscStep("storeZero")}, true)
		// A branch that runs code on one path and not on the other.
		add([]leanEscNode{
			leanEscStep(e), leanEscStep("storeZero"),
			{kind: "if", body: [][]leanEscNode{leanEscList("call")}},
		}, true)
		add([]leanEscNode{
			leanEscStep(e), leanEscStep("storeZero"),
			{kind: "ifelse", body: [][]leanEscNode{leanEscList("call"), leanEscList("send")}},
		}, false)
		// The round before took the address out: the store is after the
		// escape on the second round.
		add([]leanEscNode{loop("storeZero", e, "readDead")}, !leanEscRunsCode(e))
		add([]leanEscNode{loop("storeZero", e, "readDead", "call")}, !leanEscRunsCode(e))
		add([]leanEscNode{loop("storeZero", "readDead", e)}, true)
		add([]leanEscNode{leanEscStep(e), loop("storeZero", "readDead")}, true)
		add([]leanEscNode{leanEscStep(e), loop("storeZero", "call", "readDead")}, false)
	}

	return out
}

// leanEscRunsCode reports whether the escape runs code as well.
func leanEscRunsCode(escape string) bool {
	return escape == "pass" || escape == "goPass" || escape == "deferPass"
}

// leanEscRandomFuncs draws n functions from one seed.
func leanEscRandomFuncs(seed uint64, n int, named, inLoop, bare bool) []leanEscFunc {
	rng := rand.New(rand.NewPCG(seed, seed*2654435761+1))
	var out []leanEscFunc
	for range n {
		body := leanEscRandom(rng, 0, false)
		if inLoop {
			body = leanEscRandom(rng, 1, true)
		}
		// Most functions escape the address and store a zero, since the rule
		// is silent on the others.
		if !leanEscHas(body, leanEscIsStep(leanEscEscapes)) && rng.IntN(10) != 0 {
			at := 0
			if rng.IntN(2) == 0 {
				at = rng.IntN(len(body) + 1)
			}
			esc := leanEscStep([]string{"hold", "pass", "holdClosure"}[rng.IntN(3)])
			body = append(body[:at], append([]leanEscNode{esc}, body[at:]...)...)
		}
		if !leanEscHas(body, leanEscIsStep(map[string]bool{"storeZero": true})) && rng.IntN(10) != 0 {
			at := rng.IntN(len(body) + 1)
			body = append(body[:at], append([]leanEscNode{leanEscStep("storeZero")}, body[at:]...)...)
		}
		ret := "return r"
		if rng.IntN(3) == 0 {
			ret = "return"
		}
		name := fmt.Sprintf("RZ%d", len(out))
		text, star, kinds := leanEscLoopText(name, body, named, inLoop, bare, ret)
		out = append(out, leanEscFunc{
			name: name, family: leanEscFamily(named, inLoop, bare), text: text, star: star, kinds: kinds, wf: true,
		})
	}

	return out
}

func leanEscFamily(named, inLoop, bare bool) string {
	switch {
	case inLoop && bare:
		return "declared in a loop with no condition"
	case inLoop:
		return "declared in a loop"
	case named:
		return "named result"
	}

	return "random"
}

// leanEscDefers is a named result and deferred literals that store into it,
// or only load it, or that call. A return in a function with a defer runs
// the deferred calls before it loads the result, so a read at the return
// never reports a store. A read before the return does, once the address is
// out.
func leanEscDefers() []leanEscFunc {
	// writes is whether the literal writes r, which takes its address out.
	lits := []struct {
		text   string
		writes bool
	}{
		{"defer func() { r = mo.Ok(1) }()", true},
		{"defer func() { _ = r }()", false},
		{"defer func() { consume(r) }()", false},
		{"defer func() { if r.IsOk() { r = mo.Err[int](errX) } }()", true},
		{"defer fill()", false},
		{"defer func() {}()", false},
	}
	var out []leanEscFunc
	for _, lit := range lits {
		for _, e := range []string{"", "hold", "pass"} {
			for _, s := range []string{"storeZero", "storeOk"} {
				for _, ret := range []string{"return r", "return"} {
					for _, read := range []bool{false, true} {
						var sb strings.Builder
						kinds := map[string]bool{"defer literal": true, s: true}
						name := fmt.Sprintf("RZ%d", len(out))
						fmt.Fprintf(&sb, "func %s(%s) (r mo.Result[int]) {\n%s\n", name, leanEscParams, lit.text)
						if e != "" {
							sb.WriteString(leanEscSteps[e] + "\n")
							kinds[e] = true
						}
						sb.WriteString(leanEscSteps[s] + "\n")
						if read {
							sb.WriteString(leanEscSteps["read"] + "\n")
							kinds["read"] = true
						}
						sb.WriteString(ret + "\n}\n")
						out = append(out, leanEscFunc{
							name: name, family: "named result", text: sb.String(), kinds: kinds, wf: true,
							first: leanEscBool((e != "" || lit.writes) && s == "storeZero" && read),
						})
					}
				}
			}
		}
	}

	return out
}

// leanEscPackages is every generated function, in packages of per functions:
// the families that are listed in full, then randomPackages packages of
// random functions, and the random ones with a named result and with a
// variable declared in a loop. A package's functions are numbered afresh, so
// the name of a function is its position in the package. The seeds are
// fixed, so the floors hold and a failure repeats.
func leanEscPackages(randomPackages, per int) [][]leanEscFunc {
	var all []leanEscFunc
	all = append(all, leanEscSpec()...)
	all = append(all, leanEscKinds()...)
	all = append(all, leanEscShapes()...)
	all = append(all, leanEscDefers()...)
	var pkgs [][]leanEscFunc
	renumber := func(fs []leanEscFunc) []leanEscFunc {
		out := make([]leanEscFunc, len(fs))
		for i, f := range fs {
			out[i] = f
			old := f.name
			out[i].name = fmt.Sprintf("RZ%d", i)
			out[i].text = strings.Replace(f.text, "func "+old+"(", "func "+out[i].name+"(", 1)
			if f.star != "" {
				out[i].star = strings.Replace(f.star, "func "+old+"(", "func "+out[i].name+"(", 1)
			}
		}

		return out
	}
	for i := 0; i < len(all); i += per {
		pkgs = append(pkgs, renumber(all[i:min(i+per, len(all))]))
	}
	for i := range randomPackages {
		pkgs = append(pkgs, renumber(leanEscRandomFuncs(uint64(i+1), per, false, false, false)))
	}
	pkgs = append(pkgs, renumber(leanEscRandomFuncs(1001, per, true, false, false)))
	pkgs = append(pkgs, renumber(leanEscRandomFuncs(2001, per, false, true, false)))
	pkgs = append(pkgs, renumber(leanEscRandomFuncs(2002, per, false, true, false)))
	pkgs = append(pkgs, renumber(leanEscRandomFuncs(3001, per, false, true, true)))

	return pkgs
}
