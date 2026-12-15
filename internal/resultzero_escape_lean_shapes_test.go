//go:build leanmodel

// The shapes the differential test of result-zero after the address escapes
// must have compared, and how many of each at least.
//
//declscope:namespace leanEscape
package internal

import (
	"maps"
	"slices"
	"testing"
)

// leanEscapeMinCompared is how many functions the test must have compared.
// Observed: 4222.
const leanEscapeMinCompared = 3166

// leanEscapeShape is a kind of function the test must have compared, and how
// many times at least.
type leanEscapeShape struct {
	name string
	min  int
	has  func(c *leanEscapeCase) bool
}

// usesAny reports whether the function has a statement of one of the kinds.
func (c *leanEscapeCase) usesAny(kinds ...string) bool {
	return slices.ContainsFunc(kinds, func(k string) bool { return c.f.kinds[k] })
}

// reportsSome reports whether the Lean model reports a store.
func (c *leanEscapeCase) reportsSome() bool { return len(c.model) > 0 }

// silentSome reports whether a store into r is not reported.
func (c *leanEscapeCase) silentSome() bool { return len(c.model) < len(c.stores) }

// hasCycle reports whether a block of the program can reach itself.
func (c *leanEscapeCase) hasCycle() bool {
	n := len(c.prog.Blocks)
	succs := make([][]int, n)
	for b, blk := range c.prog.Blocks {
		for _, p := range blk.Preds {
			succs[p] = append(succs[p], b)
		}
	}
	for start := range n {
		seen := make([]bool, n)
		work := slices.Clone(succs[start])
		for len(work) > 0 {
			x := work[len(work)-1]
			work = work[:len(work)-1]
			if x == start {
				return true
			}
			if !seen[x] {
				seen[x] = true
				work = append(work, succs[x]...)
			}
		}
	}

	return false
}

// escapeBeforeAlloc reports whether a block has an escape before the
// allocation of r, as the φ-node of a loop with no condition is, and a store
// of the zero after the allocation in the same block (same) or in another
// block (!same). These are the two tests of escapeBefore that issue #62
// needs.
func (c *leanEscapeCase) escapeBeforeAlloc(same bool) bool {
	for b, blk := range c.prog.Blocks {
		alloc := slices.Index(blk.Ops, "alloc")
		if alloc < 0 || !slices.ContainsFunc(blk.Ops[:alloc], func(op string) bool { return leanEscapeEscapes[op] }) {
			continue
		}
		if same {
			return slices.Contains(blk.Ops[alloc:], "storeZero")
		}
		for o, other := range c.prog.Blocks {
			if o != b && slices.Contains(other.Ops, "storeZero") {
				return true
			}
		}
	}

	return false
}

// countOp counts the ops of one name in the program.
func (c *leanEscapeCase) countOp(name string) int {
	n := 0
	for _, blk := range c.prog.Blocks {
		for _, op := range blk.Ops {
			if op == name {
				n++
			}
		}
	}

	return n
}

// leanEscapeMinKind is how many compared functions must use each kind of
// statement. Observed: 222 at least.
const leanEscapeMinKind = 55

// leanEscapeShapeList lists the floors that are not one per kind of statement.
var leanEscapeShapeList = []leanEscapeShape{
	// observed 1407
	{"reported", 351, func(c *leanEscapeCase) bool { return c.reportsSome() }},
	// observed 2815
	{"silent", 703, func(c *leanEscapeCase) bool { return !c.reportsSome() }},
	// observed 896
	{"a store into r is reported and another is not", 224, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.silentSome()
	}},
	// observed 47
	{"no escape, silent", 11, func(c *leanEscapeCase) bool {
		return !c.usesAny("hold", "holdClosure", "pass", "goPass", "deferPass") && !c.reportsSome()
	}},
	// observed 769
	{"reported, the address is held", 192, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("hold")
	}},
	// observed 513
	{"reported, a closure holds the address", 128, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("holdClosure")
	}},
	// observed 679
	{"reported, the address is passed to a call", 169, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("pass")
	}},
	// observed 222
	{"reported, the address is passed to go or defer", 55, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("goPass", "deferPass")
	}},
	// observed 1956
	{"silent, the address is held", 489, func(c *leanEscapeCase) bool {
		return !c.reportsSome() && c.usesAny("hold", "holdClosure")
	}},
	// observed 1673
	{"silent, the address is passed", 418, func(c *leanEscapeCase) bool {
		return !c.reportsSome() && c.usesAny("pass", "goPass", "deferPass")
	}},
	// observed 646
	{"reported, a store of Ok comes after a store of the zero", 161, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("storeOk", "storeErr", "storeCall") && c.usesAny("storeZero")
	}},
	// observed 424
	{"a loop, reported", 106, func(c *leanEscapeCase) bool { return c.reportsSome() && c.hasCycle() }},
	// observed 335
	{"a loop, silent", 83, func(c *leanEscapeCase) bool { return !c.reportsSome() && c.hasCycle() }},
	// observed 930
	{"several reads", 232, func(c *leanEscapeCase) bool { return c.countOp("read") > 1 }},
	// observed 855
	{"several stores of the zero", 213, func(c *leanEscapeCase) bool { return c.countOp("storeZero") > 1 }},
	// observed 121
	{"reported, a self-copy store-back is on the way", 30, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("copyBack")
	}},
	// observed 28
	{"reported, a named result with a deferred literal", 7, func(c *leanEscapeCase) bool {
		return c.reportsSome() && c.usesAny("defer literal")
	}},
	// observed 116
	{"silent, a named result with a deferred literal", 29, func(c *leanEscapeCase) bool {
		return !c.reportsSome() && c.usesAny("defer literal")
	}},
	// observed 85
	{"the design says the first store is reported", 21, func(c *leanEscapeCase) bool {
		return c.f.first != nil && *c.f.first
	}},
	// observed 193
	{"the design says the first store is silent", 48, func(c *leanEscapeCase) bool {
		return c.f.first != nil && !*c.f.first
	}},
	// observed 77
	{"declared in a loop, reported", 19, func(c *leanEscapeCase) bool {
		return c.f.family == "declared in a loop" && c.reportsSome() && c.wf
	}},
	// observed 116
	{"declared in a loop, silent", 29, func(c *leanEscapeCase) bool {
		return c.f.family == "declared in a loop" && !c.reportsSome() && c.wf
	}},
	// observed 38
	{"declared in a loop with no condition, reported", 9, func(c *leanEscapeCase) bool {
		return c.f.family == "declared in a loop with no condition" && c.reportsSome() && c.wf
	}},
	// observed 62
	{"declared in a loop with no condition, silent", 15, func(c *leanEscapeCase) bool {
		return c.f.family == "declared in a loop with no condition" && !c.reportsSome() && c.wf
	}},
	// observed 43
	{"an escape before the allocation in its block, and a store of the zero in that block", 10, func(c *leanEscapeCase) bool {
		return c.escapeBeforeAlloc(true)
	}},
	// observed 52
	{"an escape before the allocation in its block, and a store of the zero in another block", 13, func(c *leanEscapeCase) bool {
		return c.escapeBeforeAlloc(false)
	}},
	// observed 243
	{"a named result", 60, func(c *leanEscapeCase) bool { return c.f.family == "named result" }},
	// observed 1158
	{"a random function", 289, func(c *leanEscapeCase) bool { return c.f.family == "random" }},
	// observed 574
	{"reported, a random function", 143, func(c *leanEscapeCase) bool {
		return c.f.family == "random" && c.reportsSome()
	}},
	// observed 583
	{"silent, a random function with an escape", 145, func(c *leanEscapeCase) bool {
		return c.f.family == "random" && !c.reportsSome() &&
			c.usesAny("hold", "holdClosure", "pass", "goPass", "deferPass")
	}},
}

// leanEscapeFloors fails the test when a shape that must be generated was not,
// and logs how many there were of each.
func leanEscapeFloors(t *testing.T, cases []*leanEscapeCase, skipped map[string]int) {
	t.Helper()
	skippedTotal := 0
	for _, reason := range slices.Sorted(maps.Keys(skipped)) {
		skippedTotal += skipped[reason]
		t.Logf("skipped %5d: %s", skipped[reason], reason)
	}
	total := len(cases) + skippedTotal
	t.Logf("compared %d of %d functions, skipped %d", len(cases), total, skippedTotal)
	if len(cases) < leanEscapeMinCompared {
		t.Errorf("compared %d functions, want at least %d", len(cases), leanEscapeMinCompared)
	}
	if skippedTotal*100 > total*leanEscapeMaxSkippedPercent {
		t.Errorf("skipped %d of %d functions, want at most %d%%", skippedTotal, total, leanEscapeMaxSkippedPercent)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-62s %5d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d functions, want at least %d", name, n, min)
		}
	}
	for _, kind := range slices.Sorted(maps.Keys(leanEscapeSteps)) {
		n := 0
		for _, c := range cases {
			if c.f.kinds[kind] {
				n++
			}
		}
		floor("a statement of kind "+kind, n, leanEscapeMinKind)
	}
	for _, s := range leanEscapeShapeList {
		n := 0
		for _, c := range cases {
			if s.has(c) {
				n++
			}
		}
		floor(s.name, n, s.min)
	}
}
