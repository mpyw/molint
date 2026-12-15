//go:build leanmodel

// The oracle of the memory pairing rule. It runs the generated functions of
// TestMemoryPairingAgreesWithLean, the ones whose results the SSA keeps in
// memory because a defer or a function literal captures them, on every
// sequence of choices that fits a budget of calls. It holds what each return
// hands back, the pointer and the second result beside it, to the pairs that
// the Lean run semantics (proof/Molint/Memory/Runs.lean) says a run can hand
// back there.
//
// A return records what it stores or loads, before the deferred calls run. A
// variable that the rule follows is only loaded by a deferred literal, so the
// caller gets the same value. A variable that a literal writes or whose
// address is passed on is not followed: the model reads each load of it as a
// value from outside, and the return is coarse (leanOracleRet.coarse), so only
// what the runs hand back being in the model's list is held there.
//
//declscope:namespace leanMemory
package internal

import (
	"go/ast"
	"go/parser"
	"go/token"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/ssa"
)

// leanMemoryOracleBlocks lists the blocks the memory model has: all but the one
// that recovers from a panic, since no run starts there.
func leanMemoryOracleBlocks(fn *ssa.Function) []*ssa.BasicBlock {
	var out []*ssa.BasicBlock
	for _, b := range fn.Blocks {
		if b != fn.Recover {
			out = append(out, b)
		}
	}

	return out
}

// leanMemoryOracleUnfollowed reports whether a variable of the program is in
// memory and the rule does not follow it: a literal writes it, or its address
// is passed on. A variable that SSA lifts has no allocation event.
func leanMemoryOracleUnfollowed(p *leanMemoryProg) bool {
	for _, b := range p.Blocks {
		for _, e := range b.Events {
			if (e.E == "allocU" && !p.Fu) || (e.E == "allocS" && !p.Fs) {
				return true
			}
		}
	}

	return false
}

// leanMemoryOracleFixed splits the fixed programs of the memory test into one
// source per function, without the comment above it.
func leanMemoryOracleFixed(t *testing.T) map[string]string {
	t.Helper()
	const prefix = "package p\n\n"
	src := prefix + leanMemoryFixedSource
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "fixed.go", src, 0)
	if err != nil {
		t.Fatal(err)
	}
	out := make(map[string]string)
	for _, d := range file.Decls {
		if fd, ok := d.(*ast.FuncDecl); ok {
			out[fd.Name.Name] = src[fset.Position(fd.Pos()).Offset:fset.Position(fd.End()).Offset] + "\n"
		}
	}

	return out
}

func TestMemoryPairingMatchesRuns(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanMemoryWriteSources(t, dir)
	sink := &leanMemorySink{packages: make(map[string]*leanMemoryPackage)}
	infos := make(map[string]*leanOracleFnInfo)
	analysistest.Run(t, dir, leanOracleProbe("leanoraclemem", leanMemoryProbe(sink), leanGenerated, leanMemoryOracleBlocks, infos, new(sync.Mutex)), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, _ := leanMemoryCollect(t, sink, sources, paths)
	// The fixed programs are listed by name in the sources of the memory test.
	fixed := leanMemoryOracleFixed(t)
	oracleSources := make(map[string]string, len(sources))
	for name, src := range sources {
		oracleSources[name] = src
	}
	for _, name := range leanMemoryFixedNames {
		text, ok := fixed[name]
		if !ok {
			t.Fatalf("the fixed program %s has no source", name)
		}
		oracleSources["memfixed."+name] = text
	}
	fam := &leanOracleFamily{
		fl: leanPairingOracleFlavor, zero: [2]bool{true, true}, sources: oracleSources, infos: infos,
		rets: make(map[string][]*leanOracleRet), starts: make(map[string]map[string]int),
		request: leanPairingOracleRequest("memoryruns"), model: leanPairingOracleModel,
		fixedPkg: "memfixed", fixed: leanMemoryOracleFixedWants(), floors: leanMemoryOracleFloors,
		minFunctions: 3580, minSeveral: 872, minDeepened: 17, maxUndecided: 0, wfFn: "memory",
	}
	for _, c := range cases {
		fam.rets[c.pkg+"."+c.fn] = append(fam.rets[c.pkg+"."+c.fn], &leanOracleRet{
			pkg: c.pkg, fn: c.fn, line: c.line, analyzer: sink.packages[c.pkg].reported[c.pos],
			coarse: leanMemoryOracleUnfollowed(c.prog), prog: c.prog,
		})
	}
	for _, path := range paths {
		fam.starts[path] = leanOracleStarts(t, dir, path)
	}
	fam.run(t, start)
}

// leanMemoryOracleFixedWants is what the returns of the fixed programs hand back,
// worked out by hand. These have a loop that stores a different value each
// time round, so what a return hands back depends on which iteration it is.
func leanMemoryOracleFixedWants() map[string][]leanOracleWant {
	all := leanPairingOracleSet("val/ok", "val/bad", "nil/ok", "nil/bad")
	return map[string][]leanOracleWant{
		// The first iteration loads (&T{}, true), and every later one (nil,
		// false): no run returns the nil with the true.
		"LoopLoads": {{
			leanPairingOracleSet("val/bad", "nil/ok"),
			leanPairingOracleSet("val/bad", "nil/ok"),
		}},
		// The load of s reads what the previous iteration left, on either
		// branch, so the nil of one iteration comes with the true of the one
		// before it.
		"LoopLoad":  {{all, all}},
		"LoopLoadU": {{all, all}},
	}
}

// leanMemoryOracleFloors is how many returns of each shape the test must have
// compared, a quarter of what the generators gave when it was written.
var leanMemoryOracleFloors = map[string]int{
	"no other branch, no run hands back the zero value":                                      1176,
	"no other branch, the zero value from constants on a run with no bad value from outside": 973,
	"no other branch, the zero value only when a bad value came from outside":                825,
	"no other branch, both the zero value and another":                                       1216,
	"no other branch, no run reaches the return within the budget":                           5,
	"other branches, the runs hand back what the model lists":                                142,
	"other branches, the model lists more than the runs hand back":                           10,
	"other branches, the zero value from constants on a run with no bad value from outside":  48,
	"the exploration of the function ran past the budget":                                    2026,
	"a value the model does not follow, so only the runs in the model are held":              1660,
}
