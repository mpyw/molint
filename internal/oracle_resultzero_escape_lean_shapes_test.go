//go:build leanmodel

// The shapes the oracle of result-zero after the address escapes must have
// compared, and how many of each at least. A shape that no generated function
// has is a branch of the run semantics that no run reaches.
//
//declscope:namespace leanEsc
package internal

import (
	"maps"
	"slices"
	"testing"
)

// leanEscOracleMinFunctions is how many functions the oracle must have run.
// Observed: 3502.
const leanEscOracleMinFunctions = 2626

// leanEscOracleMinKind is how many compared functions must use each kind of
// statement. Observed: 73 at least.
const leanEscOracleMinKind = 18

// leanEscOracleShape is a kind of function the oracle must have compared, and
// how many times at least.
type leanEscOracleShape struct {
	name string
	min  int
	has  func(r *leanEscOracleCase) bool
}

// sees reports whether a run read what ok says at some read.
func (r *leanEscOracleCase) sees(ok func(leanEscOracleSeen) bool) bool {
	for rd := range r.real {
		if ok(rd) {
			return true
		}
	}

	return false
}

// seesBoth reports whether one read saw the zero in one run and another value
// in another.
func (r *leanEscOracleCase) seesBoth() bool {
	zero, other := make(map[int]bool), make(map[int]bool)
	for rd := range r.real {
		if rd.Zero {
			zero[rd.Line] = true
		} else {
			other[rd.Line] = true
		}
	}
	for line := range zero {
		if other[line] {
			return true
		}
	}

	return false
}

// zeroStore reports whether a store of the zero is, for the analyzer,
// reported (or not).
func (r *leanEscOracleCase) zeroStore(reported bool) bool {
	for slot := range r.stores {
		if r.prog.Blocks[slot[0]].Ops[slot[1]] == "storeZero" && r.goReported[slot] == reported {
			return true
		}
	}

	return false
}

// analyzerAndRun reports whether the analyzer reports some store whose zero
// a run read.
func (r *leanEscOracleCase) analyzerAndRun() bool {
	for slot := range r.stores {
		if r.goReported[slot] && r.reads(slot) {
			return true
		}
	}

	return false
}

// leanEscOracleShapeList lists the floors that are not one per kind of
// statement.
var leanEscOracleShapeList = []leanEscOracleShape{
	// observed 1076
	{"a read sees the zero of a store made after the address was out, with no code since", 269, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src != 0 && s.SrcOut && s.Quiet })
	}},
	// observed 930
	{"a read sees the zero of a store made after the address was out, and code ran since", 232, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src != 0 && s.SrcOut && !s.Quiet })
	}},
	// observed 653
	{"a read sees the zero of a store made before the address was out", 163, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src != 0 && !s.SrcOut })
	}},
	// observed 227
	{"a read sees the zero of the allocation, and nothing ran", 56, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src == 0 && s.Quiet })
	}},
	// observed 2027
	{"a read sees a value that code wrote, and it is not the zero", 506, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return !s.Zero && s.Src == 0 })
	}},
	// observed 1668
	{"a read sees a value that a store wrote, and it is not the zero", 417, func(r *leanEscOracleCase) bool {
		return r.sees(func(s leanEscOracleSeen) bool { return !s.Zero && s.Src != 0 })
	}},
	// observed 2150
	{"a read sees the zero in one run and another value in another", 537, (*leanEscOracleCase).seesBoth},
	// observed 353
	{"the exploration ran past the budget", 88, func(r *leanEscOracleCase) bool { return r.cut > 0 }},
	// observed 1831
	{"the address is held", 457, func(r *leanEscOracleCase) bool { return r.usesAny("hold") }},
	// observed 1022
	{"a closure holds the address", 255, func(r *leanEscOracleCase) bool { return r.usesAny("holdClosure") }},
	// observed 1927
	{"the address is passed to a call", 481, func(r *leanEscOracleCase) bool { return r.usesAny("pass", "goPass") }},
	// observed 347
	{"a loop", 86, (*leanEscOracleCase).hasCycle},
	// observed 201
	{"a loop, and a read sees the zero of a store made after the address was out", 50, func(r *leanEscOracleCase) bool {
		return r.hasCycle() && r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src != 0 && s.SrcOut })
	}},
	// observed 433
	{"several reads", 108, func(r *leanEscOracleCase) bool { return r.countOp("read") > 1 }},
	// observed 12
	{"a named result", 3, func(r *leanEscOracleCase) bool { return r.f.family == "named result" }},
	// observed 121
	{"declared in a loop", 30, func(r *leanEscOracleCase) bool { return r.f.family == "declared in a loop" }},
	// observed 69
	{"declared in a loop with no condition", 17, func(r *leanEscOracleCase) bool {
		return r.f.family == "declared in a loop with no condition"
	}},
	// observed 751
	{"a random function", 187, func(r *leanEscOracleCase) bool { return r.f.family == "random" }},
	// observed 1076
	{"the analyzer reports a store, and a run reads its zero", 269, (*leanEscOracleCase).analyzerAndRun},
	// observed 1849
	{"the analyzer is silent on a store of the zero, and no run reads it", 462, func(r *leanEscOracleCase) bool {
		for slot := range r.stores {
			if r.prog.Blocks[slot[0]].Ops[slot[1]] == "storeZero" && !r.goReported[slot] && !r.reads(slot) {
				return true
			}
		}

		return false
	}},
	// observed 553
	{"the analyzer is silent on a store of the zero that a run reads before the address was out", 138, func(r *leanEscOracleCase) bool {
		return r.zeroStore(false) && r.sees(func(s leanEscOracleSeen) bool { return s.Zero && s.Src != 0 && !s.SrcOut })
	}},
	// observed 19
	{"a store of the zero that the analyzer reports needs more than the first budget", 4, func(r *leanEscOracleCase) bool {
		return r.deepened
	}},
}

// leanEscOracleFloors fails the test when a shape that must be compared was
// not, and logs how many there were of each.
func leanEscOracleFloors(t *testing.T, results []*leanEscOracleCase) {
	t.Helper()
	t.Logf("compared %d functions", len(results))
	if len(results) < leanEscOracleMinFunctions {
		t.Errorf("compared %d functions, want at least %d", len(results), leanEscOracleMinFunctions)
	}
	floor := func(name string, n, min int) {
		t.Logf("shape %-100s %5d (floor %d)", name, n, min)
		if n < min {
			t.Errorf("shape %q: %d functions, want at least %d", name, n, min)
		}
	}
	kinds := make(map[string]bool)
	for k := range leanEscSteps {
		if !slices.Contains(leanEscOracleSkipKinds, k) && k != "copyBack" {
			kinds[k] = true
		}
	}
	for _, kind := range slices.Sorted(maps.Keys(kinds)) {
		n := 0
		for _, r := range results {
			if r.f.kinds[kind] {
				n++
			}
		}
		floor("a statement of kind "+kind, n, leanEscOracleMinKind)
	}
	for _, s := range leanEscOracleShapeList {
		n := 0
		for _, r := range results {
			if s.has(r) {
				n++
			}
		}
		floor(s.name, n, s.min)
	}
}
