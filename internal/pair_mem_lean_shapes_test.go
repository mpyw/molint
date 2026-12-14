//go:build leanmodel

// What the memory test knows of a program as the model reads it, apart from
// what the model answers: the clauses of Prog.wf, computed a second time,
// and the shapes the test must have compared.
//
//declscope:namespace lean
package internal

import (
	"maps"
	"slices"
	"testing"
)

const (
	// leanMemMinCompared is how many programs the Lean model must have judged.
	// Observed: 19178.
	leanMemMinCompared = 4800
	// leanMemMaxSkippedPercent is the share of the programs the test may drop.
	// Observed: 12.
	leanMemMaxSkippedPercent = 40
)

// leanMemGraph is the control-flow graph of a program, with what each block
// reaches.
type leanMemGraph struct {
	prog  *leanMemProg
	reach [][]bool
}

func (p *leanMemProg) graph() *leanMemGraph {
	n := len(p.Blocks)
	g := &leanMemGraph{prog: p, reach: make([][]bool, n)}
	succ := make([][]int, n)
	for b, blk := range p.Blocks {
		for _, e := range blk.Edges {
			succ[e.Pred] = append(succ[e.Pred], b)
		}
	}
	for a := range n {
		g.reach[a] = make([]bool, n)
		g.reach[a][a] = true
		stack := []int{a}
		for len(stack) > 0 {
			x := stack[len(stack)-1]
			stack = stack[:len(stack)-1]
			for _, y := range succ[x] {
				if !g.reach[a][y] {
					g.reach[a][y] = true
					stack = append(stack, y)
				}
			}
		}
	}

	return g
}

// onCycle reports whether b can reach itself by one edge or more.
func (g *leanMemGraph) onCycle(b int) bool {
	for c, blk := range g.prog.Blocks {
		for _, e := range blk.Edges {
			if e.Pred == b && g.reach[c][b] {
				return true
			}
		}
	}

	return false
}

// dominates reports whether every path from the entry to b passes a.
func (g *leanMemGraph) dominates(a, b int) bool {
	if a == b {
		return true
	}
	seen := make([]bool, len(g.prog.Blocks))
	var visit func(x int) bool
	visit = func(x int) bool {
		if x == a || seen[x] {
			return false
		}
		if x == b {
			return true
		}
		seen[x] = true
		for c, blk := range g.prog.Blocks {
			for _, e := range blk.Edges {
				if e.Pred == x && visit(c) {
					return true
				}
			}
		}

		return false
	}

	return !visit(0)
}

func (b leanMemBlock) hasStore() bool {
	return slices.ContainsFunc(b.Events, func(e leanMemEvent) bool { return e.E == "storeU" || e.E == "storeS" })
}

// operands lists what each φ-node and each store takes: the pointer and the
// second-result operands of the edges of blocks that have the φ-node, and the
// operands of the stores.
func (p *leanMemProg) operands() []leanMemRef {
	var out []leanMemRef
	for _, blk := range p.Blocks {
		for _, e := range blk.Edges {
			if blk.U {
				out = append(out, e.Uop)
			}
			if blk.S {
				out = append(out, e.Sop)
			}
		}
		for _, ev := range blk.Events {
			if ev.Op != nil {
				out = append(out, *ev.Op)
			}
		}
	}

	return out
}

// clauses computes the clauses of Prog.wf that are not about go/ssa, from
// the program, as the Lean model names them.
func (p *leanMemProg) clauses() map[string]bool {
	g := p.graph()
	out := map[string]bool{
		"coherent":      true,
		"deadCheck":     true,
		"loadOperand":   true,
		"phiAfterStore": true,
		"constOps":      true,
	}
	if p.RetP.isPhi() && p.RetS.isPhi() && p.RetP.block != p.RetS.block {
		out["coherent"] = false
	}
	if p.RetCheck == "isNil" && (p.RetP.name == "lit" || p.RetP.isLoad()) {
		out["deadCheck"] = false
	}
	for _, blk := range p.Blocks {
		for _, e := range blk.Edges {
			if blk.U && blk.S && e.Uop.isPhi() && e.Sop.isPhi() && e.Uop.block != e.Sop.block {
				out["coherent"] = false
			}
			if blk.U && e.Ucheck == "isNil" && (e.Uop.name == "lit" || e.Uop.isLoad()) {
				out["deadCheck"] = false
			}
		}
		for _, ev := range blk.Events {
			if ev.E == "storeU" && ev.Chk == "isNil" && (ev.Op.name == "lit" || ev.Op.isLoad()) {
				out["deadCheck"] = false
			}
			if ev.Op != nil && (ev.Op.isPhi() || ev.Op.isLoad()) {
				out["constOps"] = false
			}
		}
	}
	chained := make(map[int]bool)
	for _, op := range p.operands() {
		if op.isLoad() {
			out["loadOperand"] = false
		}
		if op.isPhi() {
			chained[op.block] = true
		}
	}
	for r := range chained {
		for s, blk := range p.Blocks {
			if blk.hasStore() && s != 0 && s != r && g.reach[s][r] {
				out["phiAfterStore"] = false
			}
		}
	}
	return out
}

// leanMemShape is a kind of program the test must have compared, and how many
// times at least. A shape of the exact kind is counted among the programs
// that pass Prog.wf, where the rule is held to the runs.
type leanMemShape struct {
	name  string
	min   int
	exact bool
	has   func(c *leanMemCase, g *leanMemGraph) bool
}

// loads says whether the return pair is two loads, or a φ-node and a load.
func (c *leanMemCase) loads() (p, s bool) { return c.prog.RetP.isLoad(), c.prog.RetS.isLoad() }

// storeAfter reports whether some store, into the variable of the load at
// (b, i), can run after it: later in its block, or in a block it reaches
// other than itself, or in its own block when that is on a cycle.
func (p *leanMemProg) storeAfter(g *leanMemGraph, b, i int, kind string) bool {
	isStore := func(e leanMemEvent) bool { return e.E == "store"+kind }
	if slices.ContainsFunc(p.Blocks[b].Events[i+1:], isStore) {
		return true
	}
	for x, blk := range p.Blocks {
		if g.reach[b][x] && (x != b || g.onCycle(b)) && slices.ContainsFunc(blk.Events, isStore) {
			return true
		}
	}

	return false
}

var leanMemShapes = []leanMemShape{
	// observed 9354
	{"error results", 3118, false, func(c *leanMemCase, _ *leanMemGraph) bool { return !c.boolS }},
	// observed 9458
	{"bool results", 3152, false, func(c *leanMemCase, _ *leanMemGraph) bool { return c.boolS }},
	// observed 4683
	{"reported", 1561, false, func(c *leanMemCase, _ *leanMemGraph) bool { return c.reports }},
	// observed 14129
	{"silent", 4709, false, func(c *leanMemCase, _ *leanMemGraph) bool { return !c.reports }},
	// observed 2454
	{"reported, well formed", 818, true, func(c *leanMemCase, _ *leanMemGraph) bool { return c.reports }},
	// observed 8203
	{"silent, well formed", 2734, true, func(c *leanMemCase, _ *leanMemGraph) bool { return !c.reports }},
	// observed 5179
	{"two loads, the pointer one first, in one block", 1726, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		p, s := c.loads()
		return p && s && c.prog.RetP.block == c.prog.RetS.block && c.prog.RetP.event < c.prog.RetS.event
	}},
	// observed 132
	{"two loads, the second result one first, in one block", 44, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		p, s := c.loads()
		return p && s && c.prog.RetP.block == c.prog.RetS.block && c.prog.RetS.event < c.prog.RetP.event
	}},
	// observed 17
	{"two loads, the pointer one in a block that dominates the other", 5, true, func(c *leanMemCase, g *leanMemGraph) bool {
		p, s := c.loads()
		return p && s && c.prog.RetP.block != c.prog.RetS.block && g.dominates(c.prog.RetP.block, c.prog.RetS.block)
	}},
	// observed 42
	{"two loads, the second result one in a block that dominates the other", 14, true, func(c *leanMemCase, g *leanMemGraph) bool {
		p, s := c.loads()
		return p && s && c.prog.RetP.block != c.prog.RetS.block && g.dominates(c.prog.RetS.block, c.prog.RetP.block)
	}},
	// observed 711
	{"two loads, neither dominates: they are the values of two stores", 237, false, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.restoresOnBranches(g)
	}},
	// observed 1155
	{"two loads, reported, well formed", 385, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		p, s := c.loads()
		return p && s && c.reports
	}},
	// observed 136
	{"a φ-node and a load", 45, true, func(c *leanMemCase, _ *leanMemGraph) bool { return c.phiAndLoad() }},
	// observed 42
	{"a φ-node and a load, reported, well formed", 14, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		return c.phiAndLoad() && c.reports
	}},
	// observed 33
	{"a φ-node and a load, the load in a later block than the φ-node", 11, true, func(c *leanMemCase, g *leanMemGraph) bool {
		r := c.prog
		switch {
		case r.RetP.isPhi() && r.RetS.isLoad():
			return r.RetS.block != r.RetP.block && g.dominates(r.RetP.block, r.RetS.block)
		case r.RetS.isPhi() && r.RetP.isLoad():
			return r.RetP.block != r.RetS.block && g.dominates(r.RetS.block, r.RetP.block)
		}

		return false
	}},
	// observed 114
	{"a φ-node and a load, a store on a branch before the φ-node", 38, true, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.phiAndLoad() && c.branchStore(g, true)
	}},
	// observed 29
	{"a φ-node and a load, a store on a branch after the φ-node", 9, true, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.phiAndLoad() && c.branchStore(g, false)
	}},
	// observed 172
	{"the second result is loaded early, and stored after the load", 57, true, func(c *leanMemCase, g *leanMemGraph) bool {
		r := c.prog
		return r.RetS.isLoad() && r.storeAfter(g, r.RetS.block, r.RetS.event, "S")
	}},
	// observed 117
	{"the pointer is loaded early, and stored after the load", 39, true, func(c *leanMemCase, g *leanMemGraph) bool {
		r := c.prog
		return r.RetP.isLoad() && r.storeAfter(g, r.RetP.block, r.RetP.event, "U")
	}},
	// observed 47
	{"a load is read early, stored after, and the pair is reported", 15, true, func(c *leanMemCase, g *leanMemGraph) bool {
		r := c.prog
		return c.reports && (r.RetS.isLoad() && r.storeAfter(g, r.RetS.block, r.RetS.event, "S") ||
			r.RetP.isLoad() && r.storeAfter(g, r.RetP.block, r.RetP.event, "U"))
	}},
	// observed 2248
	{"a store in a loop", 749, true, func(c *leanMemCase, g *leanMemGraph) bool { return c.storeInLoop(g) }},
	// observed 577
	{"a store in a loop, reported", 192, true, func(c *leanMemCase, g *leanMemGraph) bool { return c.reports && c.storeInLoop(g) }},
	// observed 6654
	{"an escaped variable that is loaded", 2218, false, func(c *leanMemCase, _ *leanMemGraph) bool { return c.escapedLoad() }},
	// observed 3398
	{"an escaped variable that is loaded, well formed", 1132, true, func(c *leanMemCase, _ *leanMemGraph) bool { return c.escapedLoad() }},
	// observed 6093
	{"a variable followed, loaded, and stored an &T{} or a good value", 2031, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		return c.prog.Fu && c.prog.hasStoreOf("U", "lit") || c.prog.Fs && c.prog.hasStoreOf("S", "good")
	}},
	// observed 7326
	{"a store from outside", 2442, true, func(c *leanMemCase, _ *leanMemGraph) bool {
		return c.prog.hasStoreOf("U", "out") || c.prog.hasStoreOf("S", "out")
	}},
	// observed 1988
	{"a φ-node stored", 662, false, func(c *leanMemCase, _ *leanMemGraph) bool {
		return c.prog.hasStoreOf("U", "phi") || c.prog.hasStoreOf("S", "phi")
	}},
	// observed 1462
	{"a load stored back in a loop (issue #61)", 487, false, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.loadStoredInLoop(g)
	}},
	// observed 409
	{"a load stored back in a loop, reported", 136, false, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.reports && c.loadStoredInLoop(g)
	}},
	// observed 246
	{"φ-nodes of two blocks stored (issue #65)", 82, false, func(c *leanMemCase, _ *leanMemGraph) bool {
		return c.prog.storedPhiBlocks() > 1
	}},
	// observed 418
	{"φ-nodes of two blocks stored in two blocks of a loop", 139, false, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.prog.splitStores(g)
	}},
	// observed 165
	{"φ-nodes of two blocks stored in two blocks of a loop, reported", 55, false, func(c *leanMemCase, g *leanMemGraph) bool {
		return c.reports && c.prog.splitStores(g)
	}},
}

// splitStores reports whether a store of a φ-node into u and one into s,
// of φ-nodes of different blocks, are in different blocks that reach each
// other: a run may make them in different rounds.
func (p *leanMemProg) splitStores(g *leanMemGraph) bool {
	type store struct{ at, phi int }
	var us, ss []store
	for b, blk := range p.Blocks {
		for _, e := range blk.Events {
			switch {
			case e.E == "storeU" && e.Op.name == "phi":
				us = append(us, store{b, e.Op.block})
			case e.E == "storeS" && e.Op.name == "phi":
				ss = append(ss, store{b, e.Op.block})
			}
		}
	}
	for _, x := range us {
		for _, y := range ss {
			if x.at != y.at && x.phi != y.phi && g.reach[x.at][y.at] && g.reach[y.at][x.at] {
				return true
			}
		}
	}

	return false
}

// loadStoredInLoop reports whether a block on a cycle stores a load: a store
// back, which the tracer and the pairing walk meet again in the next round.
func (c *leanMemCase) loadStoredInLoop(g *leanMemGraph) bool {
	for b, blk := range c.prog.Blocks {
		if g.onCycle(b) && slices.ContainsFunc(blk.Events, func(e leanMemEvent) bool {
			return (e.E == "storeU" || e.E == "storeS") && e.Op.name == "load"
		}) {
			return true
		}
	}

	return false
}

// storedPhiBlocks counts the blocks of the φ-nodes that stores take.
func (p *leanMemProg) storedPhiBlocks() int {
	blocks := map[int]bool{}
	for _, blk := range p.Blocks {
		for _, e := range blk.Events {
			if (e.E == "storeU" || e.E == "storeS") && e.Op.name == "phi" {
				blocks[e.Op.block] = true
			}
		}
	}

	return len(blocks)
}

func (c *leanMemCase) storeInLoop(g *leanMemGraph) bool {
	for b, blk := range c.prog.Blocks {
		if blk.hasStore() && g.onCycle(b) {
			return true
		}
	}

	return false
}

func (c *leanMemCase) escapedLoad() bool {
	return !c.prog.Fu && c.prog.hasLoad("U") || !c.prog.Fs && c.prog.hasLoad("S")
}

func (p *leanMemProg) hasLoad(kind string) bool {
	for _, blk := range p.Blocks {
		if slices.ContainsFunc(blk.Events, func(e leanMemEvent) bool { return e.E == "load"+kind }) {
			return true
		}
	}

	return false
}

// hasStoreOf reports whether a store into the variable takes an operand with
// the name: a constant, or "phi" or "load".
func (p *leanMemProg) hasStoreOf(kind, op string) bool {
	for _, blk := range p.Blocks {
		for _, e := range blk.Events {
			if e.E == "store"+kind && e.Op.name == op {
				return true
			}
		}
	}

	return false
}

func (c *leanMemCase) phiAndLoad() bool {
	p, s := c.loads()
	return (c.prog.RetP.isPhi() && s) || (p && c.prog.RetS.isPhi())
}

// branchStore reports whether a store into a variable sits on a branch, a
// block that does not dominate the return, before or after the block of the
// φ-node of the return.
func (c *leanMemCase) branchStore(g *leanMemGraph, before bool) bool {
	r := c.prog
	phi := r.RetP.block
	if r.RetS.isPhi() {
		phi = r.RetS.block
	}
	for b, blk := range r.Blocks {
		if !blk.hasStore() || b == phi || g.dominates(b, r.Ret) {
			continue
		}
		if before && g.reach[b][phi] || !before && g.reach[phi][b] {
			return true
		}
	}

	return false
}

// restoresOnBranches reports whether a store of the pointer and a store of
// the second result take loads in two blocks, neither of which dominates the
// other.
func (c *leanMemCase) restoresOnBranches(g *leanMemGraph) bool {
	var us, ss []leanMemRef
	for _, blk := range c.prog.Blocks {
		for _, e := range blk.Events {
			if e.Op != nil && e.Op.isLoad() {
				if e.E == "storeU" {
					us = append(us, *e.Op)
				} else {
					ss = append(ss, *e.Op)
				}
			}
		}
	}
	for _, u := range us {
		for _, s := range ss {
			if u.block != s.block && !g.dominates(u.block, s.block) && !g.dominates(s.block, u.block) {
				return true
			}
		}
	}

	return false
}

// leanMemFloors fails the test when a shape that must be generated was not,
// or too many programs were skipped, and logs how many there were of each.
func leanMemFloors(t *testing.T, cases []*leanMemCase, skipped map[string]int) {
	t.Helper()
	counts := make(map[string]int)
	wf := 0
	for _, c := range cases {
		g := c.prog.graph()
		if c.wf {
			wf++
		}
		for _, s := range leanMemShapes {
			if (!s.exact || c.wf) && s.has(c, g) {
				counts[s.name]++
			}
		}
	}
	skippedTotal := 0
	for _, reason := range slices.Sorted(maps.Keys(skipped)) {
		skippedTotal += skipped[reason]
		t.Logf("skipped %5d: %s", skipped[reason], reason)
	}
	total := len(cases) + skippedTotal
	t.Logf("compared %d of %d programs, skipped %d, well formed %d", len(cases), total, skippedTotal, wf)
	if len(cases) < leanMemMinCompared {
		t.Errorf("compared %d programs, want at least %d", len(cases), leanMemMinCompared)
	}
	if skippedTotal*100 > total*leanMemMaxSkippedPercent {
		t.Errorf("skipped %d of %d programs, want at most %d%%", skippedTotal, total, leanMemMaxSkippedPercent)
	}
	for _, s := range leanMemShapes {
		t.Logf("shape %-80s %5d (floor %d)", s.name, counts[s.name], s.min)
		if counts[s.name] < s.min {
			t.Errorf("shape %q: %d programs, want at least %d", s.name, counts[s.name], s.min)
		}
	}
}
