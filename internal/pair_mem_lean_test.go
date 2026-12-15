//go:build leanmodel

// The differential test of the return-nil pairing rule over variables that
// SSA does not lift. It reads the real SSA of generated functions, with a
// defer or a function literal that keeps u and s in memory, into the Lean
// model of proof/Molint/Memory, asks the model whether it reports each
// return, and holds the answer to what the analyzer reports. It also holds
// the model's rule to its run semantics, with a bounded search over runs.
//
//declscope:namespace leanMemory
package internal

import (
	"encoding/json"
	"fmt"
	"go/constant"
	"go/token"
	"go/types"
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"

	"golang.org/x/tools/go/analysis"
	"golang.org/x/tools/go/analysis/analysistest"
	"golang.org/x/tools/go/analysis/passes/buildssa"
	"golang.org/x/tools/go/ssa"

	"github.com/mpyw/molint/internal/leanmodel"
	"github.com/mpyw/molint/internal/nilcheck"
	"github.com/mpyw/molint/internal/rule"
)

const (
	// leanMemoryPackages packages of leanMemoryPerPackage functions each are
	// generated.
	leanMemoryPackages   = 150
	leanMemoryPerPackage = 100
	// leanMemorySearchDepth is how many visits the search over runs follows.
	leanMemorySearchDepth = 14
	// leanMemoryDeepDepth is how many visits the second search follows, for the
	// programs that the rule reports and the first search found no run of.
	leanMemoryDeepDepth = 30
)

// leanMemoryRef is a value of the model: a constant or an outside value by its
// name, the φ of a block, or the load at an event of a block.
type leanMemoryRef struct {
	name string
	// block is the block of a φ or a load, and event the index of a load.
	block, event int
}

func (r leanMemoryRef) MarshalJSON() ([]byte, error) {
	switch r.name {
	case "phi":
		return json.Marshal(map[string]int{"phi": r.block})
	case "load":
		return json.Marshal(map[string][2]int{"load": {r.block, r.event}})
	}

	return json.Marshal(r.name)
}

func (r leanMemoryRef) isPhi() bool  { return r.name == "phi" }
func (r leanMemoryRef) isLoad() bool { return r.name == "load" }

type leanMemoryEdge struct {
	Pred   int           `json:"pred"`
	Uop    leanMemoryRef `json:"uop"`
	Ucheck string        `json:"ucheck"`
	Sop    leanMemoryRef `json:"sop"`
}

// leanMemoryEvent is one event of a block: an allocation, a store or a load of
// u or of s.
type leanMemoryEvent struct {
	E   string         `json:"e"`
	Bad *bool          `json:"bad,omitempty"`
	Op  *leanMemoryRef `json:"op,omitempty"`
	Chk string         `json:"chk,omitempty"`
}

type leanMemoryBlock struct {
	U      bool              `json:"u"`
	S      bool              `json:"s"`
	Edges  []leanMemoryEdge  `json:"edges"`
	Events []leanMemoryEvent `json:"events"`
}

// leanMemoryProg is one return of a function, as the model reads it.
type leanMemoryProg struct {
	Blocks   []leanMemoryBlock `json:"blocks"`
	Ret      int               `json:"ret"`
	RetP     leanMemoryRef     `json:"retP"`
	RetCheck string            `json:"retCheck"`
	RetS     leanMemoryRef     `json:"retS"`
	Fu       bool              `json:"fu"`
	Fs       bool              `json:"fs"`
}

// leanMemoryReturn is one return of a generated function: its program, or why
// the program is outside the model.
type leanMemoryReturn struct {
	pos   token.Pos
	line  int
	fn    string
	boolS bool
	prog  *leanMemoryProg
	skip  string
}

type leanMemoryPackage struct {
	returns  []leanMemoryReturn
	reported map[token.Pos]bool
}

type leanMemorySink struct {
	mu       sync.Mutex
	packages map[string]*leanMemoryPackage
}

func (s *leanMemorySink) add(path string, p *leanMemoryPackage) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.packages[path] = p
}

// leanMemoryProbe is an analyzer that reads each generated function from the
// SSA of its pass, and then runs molint on the same pass with the reports
// captured.
func leanMemoryProbe(sink *leanMemorySink) *analysis.Analyzer {
	return &analysis.Analyzer{
		Name:     "leanmemprobe",
		Doc:      "reads generated functions into the Lean memory model, and runs molint on the same pass",
		Requires: []*analysis.Analyzer{buildssa.Analyzer},
		Run: func(pass *analysis.Pass) (any, error) {
			info, ok := pass.ResultOf[buildssa.Analyzer].(*buildssa.SSA)
			if !ok {
				return nil, ErrRunWithoutSSA
			}
			pkg := &leanMemoryPackage{reported: make(map[token.Pos]bool)}
			molint := *pass
			molint.Report = func(d analysis.Diagnostic) {
				if strings.HasSuffix(d.Message, " ["+string(rule.ReturnNil)+"]") {
					pkg.reported[d.Pos] = true
				}
			}
			if _, err := Run(&molint, Config{On: rule.OnByDefault}); err != nil {
				return nil, err
			}
			for _, fn := range info.SrcFuncs {
				if leanGenerated(fn) {
					for _, r := range leanMemoryReadFunc(fn) {
						r.line = pass.Fset.Position(r.pos).Line
						pkg.returns = append(pkg.returns, r)
					}
				}
			}
			sink.add(pass.Pkg.Path(), pkg)

			return nil, nil
		},
	}
}

// leanMemoryFn is what the reader knows of one function before it reads a
// return.
type leanMemoryFn struct {
	fn    *ssa.Function
	boolS bool
	// index is the index in the model of each block of the function: the
	// block that recovers from a panic is left out, since no run starts
	// there.
	index map[*ssa.BasicBlock]int
	// phiU and phiS are the φ of u and of s in each block of the model.
	phiU, phiS []*ssa.Phi
	// varU and varS are the allocations that u and s are in, when they are in
	// memory.
	varU, varS *ssa.Alloc
	// epilogue holds what a return statement emits to run its defers: the
	// stores of its results, and the loads that read them back. The block
	// ends at the return, so no run reads them, and they are not events.
	epilogue map[ssa.Instruction]bool
	// event is the index in its block of each instruction that is an event.
	event  map[ssa.Instruction]int
	values []ssa.Value
	blocks []leanMemoryBlock
	// slots holds the check each value has where the analyzer reads it. A
	// value that is not a φ has the same in all of its slots.
	slots map[ssa.Value]string
}

// leanMemoryReadFunc reads the SSA of fn into one program per return.
func leanMemoryReadFunc(fn *ssa.Function) []leanMemoryReturn {
	lf, skip := leanMemoryScan(fn)
	var out []leanMemoryReturn
	for _, b := range fn.Blocks {
		if b == fn.Recover {
			continue
		}
		ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return)
		if !ok {
			continue
		}
		r := leanMemoryReturn{pos: ret.Pos(), fn: fn.Name(), boolS: leanIsBool(fn.Signature.Results().At(1).Type()), skip: skip}
		if skip == "" {
			r.prog, r.skip = lf.prog(ret)
		}
		out = append(out, r)
	}

	return out
}

// leanMemoryScan reads what the returns of fn share. The reason is not empty
// when the function is outside the model.
func leanMemoryScan(fn *ssa.Function) (*leanMemoryFn, string) {
	lf := &leanMemoryFn{
		fn:       fn,
		boolS:    leanIsBool(fn.Signature.Results().At(1).Type()),
		index:    make(map[*ssa.BasicBlock]int),
		event:    make(map[ssa.Instruction]int),
		epilogue: make(map[ssa.Instruction]bool),
		slots:    make(map[ssa.Value]string),
	}
	for _, b := range fn.Blocks {
		if b != fn.Recover {
			lf.index[b] = len(lf.index)
		}
	}
	lf.phiU = make([]*ssa.Phi, len(lf.index))
	lf.phiS = make([]*ssa.Phi, len(lf.index))
	lf.values = leanValues(fn)
	if skip := lf.findVars(); skip != "" {
		return nil, skip
	}
	if skip := lf.findPhis(); skip != "" {
		return nil, skip
	}
	if skip := lf.readEvents(); skip != "" {
		return nil, skip
	}
	if skip := lf.readBlocks(); skip != "" {
		return nil, skip
	}
	if skip := lf.holdEdges(); skip != "" {
		return nil, skip
	}

	return lf, ""
}

// blocks lists the blocks of the function that the model has.
func (lf *leanMemoryFn) modelBlocks() []*ssa.BasicBlock {
	var out []*ssa.BasicBlock
	for _, b := range lf.fn.Blocks {
		if b != lf.fn.Recover {
			out = append(out, b)
		}
	}

	return out
}

// leanMemoryReturned is what the analyzer judges at result i of ret: the value
// that the return statement stored into the variable the result loads, if
// there is one, and else the result. The statement's stores carry its
// position.
func leanMemoryReturned(ret *ssa.Return, i int) ssa.Value {
	v := ret.Results[i]
	load, ok := v.(*ssa.UnOp)
	if !ok || load.Op != token.MUL || !ret.Pos().IsValid() {
		return v
	}
	instrs := ret.Block().Instrs
	for j := len(instrs) - 2; j >= 0; j-- {
		switch in := instrs[j].(type) {
		case *ssa.Store:
			if in.Addr == load.X {
				if in.Pos() == ret.Pos() {
					return in.Val
				}
				return v
			}
		case *ssa.UnOp, *ssa.RunDefers:
		default:
			return v
		}
	}

	return v
}

// findVars finds the variables u and s are in. A variable is in memory when
// an allocation of its type has a load that is not the load of a return
// statement reading the variable it just stored. A return slot, which only
// those loads read, is not a variable of the pair.
func (lf *leanMemoryFn) findVars() string {
	res := lf.fn.Signature.Results()
	slotLoads := make(map[ssa.Value]bool)
	for _, b := range lf.modelBlocks() {
		if ret, ok := b.Instrs[len(b.Instrs)-1].(*ssa.Return); ok {
			for i, v := range ret.Results {
				if leanMemoryReturned(ret, i) != v {
					slotLoads[v] = true
					lf.epilogue[v.(ssa.Instruction)] = true
				}
			}
			if ret.Pos().IsValid() {
				for _, in := range b.Instrs {
					if st, ok := in.(*ssa.Store); ok && st.Pos() == ret.Pos() {
						lf.epilogue[st] = true
					}
				}
			}
		}
	}
	for _, b := range lf.modelBlocks() {
		for _, in := range b.Instrs {
			load, ok := in.(*ssa.UnOp)
			if !ok || load.Op != token.MUL || slotLoads[load] {
				continue
			}
			a, ok := load.X.(*ssa.Alloc)
			if !ok {
				continue
			}
			elem := a.Type().(*types.Pointer).Elem()
			switch {
			case types.Identical(elem, res.At(0).Type()):
				if lf.varU != nil && lf.varU != a {
					return "two variables of the pointer type are loaded"
				}
				lf.varU = a
			case types.Identical(elem, res.At(1).Type()):
				if lf.varS != nil && lf.varS != a {
					return "two variables of the second type are loaded"
				}
				lf.varS = a
			}
		}
	}

	return ""
}

// findPhis sets the φ of u and the φ of s of each block.
func (lf *leanMemoryFn) findPhis() string {
	res := lf.fn.Signature.Results()
	for _, b := range lf.modelBlocks() {
		for _, in := range b.Instrs {
			phi, ok := in.(*ssa.Phi)
			if !ok {
				break
			}
			slot := &lf.phiU[lf.index[b]]
			switch {
			case types.Identical(phi.Type(), res.At(0).Type()):
			case types.Identical(phi.Type(), res.At(1).Type()):
				slot = &lf.phiS[lf.index[b]]
			default:
				return "a φ of another type"
			}
			if *slot != nil {
				return "two φs in a block"
			}
			*slot = phi
		}
	}

	return ""
}

// leanMemoryFollowed reports whether the loads of a are followed, read from
// the SSA: nothing but loads and stores of the variable uses its address,
// apart from function literals that only load it. The analyzer decides it
// in internal/flow/tracer.go. The test holds the two to each other.
func leanMemoryFollowed(a *ssa.Alloc) bool {
	for _, r := range *a.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
		case *ssa.Store:
			if r.Val == ssa.Value(a) {
				return false
			}
		case *ssa.MakeClosure:
			fn := r.Fn.(*ssa.Function)
			for i, b := range r.Bindings {
				if b == ssa.Value(a) && !leanMemoryOnlyLoaded(fn.FreeVars[i]) {
					return false
				}
			}
		default:
			return false
		}
	}

	return true
}

// leanMemoryOnlyLoaded reports whether v, a free variable, is only loaded, or
// bound into a function literal that only loads it.
func leanMemoryOnlyLoaded(v ssa.Value) bool {
	for _, r := range *v.Referrers() {
		switch r := r.(type) {
		case *ssa.UnOp:
		case *ssa.MakeClosure:
			fn := r.Fn.(*ssa.Function)
			for i, b := range r.Bindings {
				if b == v && !leanMemoryOnlyLoaded(fn.FreeVars[i]) {
					return false
				}
			}
		default:
			return false
		}
	}

	return true
}

// readEvents lists the events of each block: the allocation of a variable,
// each store into it, and each load of it.
func (lf *leanMemoryFn) readEvents() string {
	for _, b := range lf.modelBlocks() {
		blk := leanMemoryBlock{Events: []leanMemoryEvent{}}
		for _, in := range b.Instrs {
			ev, skip := lf.readEvent(b, in)
			if skip != "" {
				return skip
			}
			if ev != nil {
				lf.event[in] = len(blk.Events)
				blk.Events = append(blk.Events, *ev)
			}
		}
		lf.blocks = append(lf.blocks, blk)
	}

	return ""
}

// variable says which variable an address is: "U", "S" or "".
func (lf *leanMemoryFn) variable(addr ssa.Value) string {
	switch {
	case lf.varU != nil && addr == ssa.Value(lf.varU):
		return "U"
	case lf.varS != nil && addr == ssa.Value(lf.varS):
		return "S"
	}

	return ""
}

// readEvent reads one instruction as an event. The store's operand is read
// once all the events have an index, in readBlocks, so only its position is
// recorded here.
func (lf *leanMemoryFn) readEvent(b *ssa.BasicBlock, in ssa.Instruction) (*leanMemoryEvent, string) {
	if lf.epilogue[in] {
		return nil, ""
	}
	switch in := in.(type) {
	case *ssa.Alloc:
		switch lf.variable(in) {
		case "U":
			if lf.index[b] != 0 {
				return nil, "a variable is allocated outside the entry block"
			}
			return &leanMemoryEvent{E: "allocU"}, ""
		case "S":
			if lf.index[b] != 0 {
				return nil, "a variable is allocated outside the entry block"
			}
			bad := !lf.boolS
			return &leanMemoryEvent{E: "allocS", Bad: &bad}, ""
		}
	case *ssa.Store:
		switch lf.variable(in.Addr) {
		case "U":
			return &leanMemoryEvent{E: "storeU"}, ""
		case "S":
			return &leanMemoryEvent{E: "storeS"}, ""
		}
	case *ssa.UnOp:
		if in.Op == token.MUL {
			switch lf.variable(in.X) {
			case "U":
				return &leanMemoryEvent{E: "loadU"}, ""
			case "S":
				return &leanMemoryEvent{E: "loadS"}, ""
			}
		}
	}

	return nil, ""
}

// readBlocks makes the edges of the blocks, and fills in the operands and
// checks of the stores.
func (lf *leanMemoryFn) readBlocks() string {
	for _, b := range lf.modelBlocks() {
		i := lf.index[b]
		blk := &lf.blocks[i]
		blk.U, blk.S = lf.phiU[i] != nil, lf.phiS[i] != nil
		blk.Edges = make([]leanMemoryEdge, 0, len(b.Preds))
		for k, pred := range b.Preds {
			if _, ok := lf.index[pred]; !ok {
				return "a block that recovers from a panic is a predecessor"
			}
			e := leanMemoryEdge{Pred: lf.index[pred], Uop: leanMemoryRef{name: "nil"}, Ucheck: "none", Sop: leanMemoryRef{name: "bad"}}
			if blk.U {
				v := lf.phiU[i].Edges[k]
				ref, skip := lf.pointer(v)
				if skip != "" {
					return skip
				}
				e.Uop, e.Ucheck = ref, leanCheck(nilcheck.OnEdge(v, pred, b))
			}
			if blk.S {
				ref, skip := lf.second(lf.phiS[i].Edges[k])
				if skip != "" {
					return skip
				}
				e.Sop = ref
			}
			blk.Edges = append(blk.Edges, e)
		}
		for _, in := range b.Instrs {
			j, ok := lf.event[in]
			if !ok {
				continue
			}
			st, ok := in.(*ssa.Store)
			if !ok {
				continue
			}
			ev := &blk.Events[j]
			if ev.E == "storeU" {
				ref, skip := lf.pointer(st.Val)
				if skip != "" {
					return skip
				}
				ev.Op, ev.Chk = &ref, leanCheck(nilcheck.At(st.Val, b))
				if skip := lf.hold(st.Val, ev.Chk); skip != "" {
					return skip
				}
			} else {
				if lf.checkedError(st.Val) && nilcheck.At(st.Val, b) != nilcheck.Unknown {
					return "an error is checked"
				}
				ref, skip := lf.second(st.Val)
				if skip != "" {
					return skip
				}
				ev.Op = &ref
			}
		}
	}

	return ""
}

// holdEdges holds the function to what the model says: a nil check is read
// on the edge slot of a φ operand of u, at a store, and at the return. A
// check on an edge into a block with a φ that is not on a φ operand of u is
// outside the model, as is the check of an error.
func (lf *leanMemoryFn) holdEdges() string {
	for _, v := range lf.values {
		for _, b := range lf.modelBlocks() {
			i := lf.index[b]
			if lf.phiU[i] == nil && lf.phiS[i] == nil {
				continue
			}
			for k, pred := range b.Preds {
				if nilcheck.OnEdge(v, pred, b) == nilcheck.Unknown {
					continue
				}
				if lf.checkedError(v) {
					return "an error is checked"
				}
				if leanIsPointer(v.Type()) && (lf.phiU[i] == nil || lf.phiU[i].Edges[k] != v) {
					return "a pointer is checked outside a φ operand"
				}
			}
		}
	}
	for i := range lf.phiU {
		if lf.phiU[i] == nil {
			continue
		}
		for k, v := range lf.phiU[i].Edges {
			if skip := lf.hold(v, lf.blocks[i].Edges[k].Ucheck); skip != "" {
				return skip
			}
		}
	}

	return ""
}

func (lf *leanMemoryFn) checkedError(v ssa.Value) bool { return !lf.boolS && leanIsError(v.Type()) }

func (lf *leanMemoryFn) hold(v ssa.Value, check string) string {
	if _, isPhi := v.(*ssa.Phi); isPhi {
		return ""
	}
	if was, ok := lf.slots[v]; ok && was != check {
		return "a value is checked differently in two slots"
	}
	lf.slots[v] = check

	return ""
}

// prog reads one return, on top of what the function gives.
func (lf *leanMemoryFn) prog(ret *ssa.Return) (*leanMemoryProg, string) {
	b := ret.Block()
	rp, rs := leanMemoryReturned(ret, 0), leanMemoryReturned(ret, 1)
	retP, skip := lf.pointer(rp)
	if skip != "" {
		return nil, skip
	}
	retS, skip := lf.second(rs)
	if skip != "" {
		return nil, skip
	}
	for _, v := range lf.values {
		if nilcheck.At(v, b) == nilcheck.Unknown {
			continue
		}
		if lf.checkedError(v) {
			return nil, "an error is checked"
		}
		if leanIsPointer(v.Type()) && v != rp {
			return nil, "a pointer is checked at the return that is not the one returned"
		}
	}
	check := leanCheck(nilcheck.At(rp, b))
	if was, ok := lf.slots[rp]; ok && was != check {
		return nil, "a value is checked differently in two slots"
	}

	return &leanMemoryProg{
		Blocks: lf.blocks, Ret: lf.index[b], RetP: retP, RetCheck: check, RetS: retS,
		Fu: lf.varU != nil && leanMemoryFollowed(lf.varU), Fs: lf.varS != nil && leanMemoryFollowed(lf.varS),
	}, ""
}

// load is the reference of a load of variable which, when v is one.
func (lf *leanMemoryFn) load(v ssa.Value, which string) (leanMemoryRef, bool) {
	in, ok := v.(*ssa.UnOp)
	if !ok || in.Op != token.MUL || lf.variable(in.X) != which {
		return leanMemoryRef{}, false
	}

	return leanMemoryRef{name: "load", block: lf.index[in.Block()], event: lf.event[in]}, true
}

// pointer is v as a value of u.
func (lf *leanMemoryFn) pointer(v ssa.Value) (leanMemoryRef, string) {
	if r, ok := lf.load(v, "U"); ok {
		return r, ""
	}
	switch v := v.(type) {
	case *ssa.Const:
		if v.IsNil() {
			return leanMemoryRef{name: "nil"}, ""
		}
	case *ssa.Alloc:
		return leanMemoryRef{name: "lit"}, ""
	case *ssa.Phi:
		return leanMemoryRef{name: "phi", block: lf.index[v.Block()]}, ""
	case *ssa.Call, *ssa.Parameter:
		return leanMemoryRef{name: "out"}, ""
	}

	return leanMemoryRef{}, fmt.Sprintf("a pointer value of kind %T", v)
}

// second is v as a value of s.
func (lf *leanMemoryFn) second(v ssa.Value) (leanMemoryRef, string) {
	if r, ok := lf.load(v, "S"); ok {
		return r, ""
	}
	switch v := v.(type) {
	case *ssa.Const:
		switch {
		case lf.boolS && v.Value != nil && v.Value.Kind() == constant.Bool && constant.BoolVal(v.Value):
			return leanMemoryRef{name: "bad"}, ""
		case lf.boolS && v.Value != nil && v.Value.Kind() == constant.Bool:
			return leanMemoryRef{name: "good"}, ""
		case !lf.boolS && v.IsNil():
			return leanMemoryRef{name: "bad"}, ""
		}
	case *ssa.MakeInterface:
		if !lf.boolS {
			return leanMemoryRef{name: "good"}, ""
		}
	case *ssa.Phi:
		return leanMemoryRef{name: "phi", block: lf.index[v.Block()]}, ""
	case *ssa.Call, *ssa.Parameter:
		return leanMemoryRef{name: "out"}, ""
	}

	return leanMemoryRef{}, fmt.Sprintf("a second value of kind %T", v)
}

// leanMemoryCase is a program that was compared.
type leanMemoryCase struct {
	pkg string
	leanMemoryReturn
	// wf, parts, reports and found are what the Lean model answers: whether
	// the program is well formed, each clause by name, whether its rule
	// reports the return, and whether a run of the search returns the pair.
	wf, reports, found bool
	parts              map[string]bool
	analyzer           bool
}

type leanMemoryAnswer struct {
	Wf      bool            `json:"wf"`
	Parts   map[string]bool `json:"parts"`
	Reports bool            `json:"reports"`
	Found   bool            `json:"found"`
}

func TestMemoryPairingAgreesWithLean(t *testing.T) {
	start := time.Now()
	dir := t.TempDir()
	sources, paths := leanMemoryWriteSources(t, dir)
	sink := &leanMemorySink{packages: make(map[string]*leanMemoryPackage)}
	analysistest.Run(t, dir, leanMemoryProbe(sink), paths...)
	if t.Failed() {
		t.FailNow()
	}
	cases, skipped := leanMemoryCollect(t, sink, sources, paths)
	requests := make([]map[string]any, len(cases))
	for i, c := range cases {
		requests[i] = map[string]any{"fn": "memory", "prog": c.prog, "depth": leanMemorySearchDepth}
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanMemoryAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		c := cases[i]
		c.wf, c.parts, c.reports, c.found = a.Wf, a.Parts, a.Reports, a.Found
		c.analyzer = sink.packages[c.pkg].reported[c.pos]
	}
	leanMemoryDeepen(t, cases)
	leanMemoryAgree(t, cases, sources)
	leanMemoryClauses(t, cases, sources)
	leanMemoryExact(t, cases, sources)
	leanMemoryFixedCases(t, cases)
	leanMemoryFloors(t, cases, skipped)
	if path := os.Getenv("MOLINT_MEM_DUMP"); path != "" {
		var sb strings.Builder
		for _, c := range cases {
			line, _ := json.Marshal(map[string]any{"name": c.pkg + "." + c.fn, "line": c.line, "wf": c.wf, "reports": c.reports, "found": c.found, "prog": c.prog})
			sb.Write(line)
			sb.WriteByte('\n')
		}
		if err := os.WriteFile(path, []byte(sb.String()), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	t.Logf("wall time %s", time.Since(start).Round(time.Millisecond))
}

// leanMemoryWriteSources writes the generated packages under dir, a GOPATH, and
// returns the source of each function by "package.function" and the import
// paths.
func leanMemoryWriteSources(t *testing.T, dir string) (map[string]string, []string) {
	t.Helper()
	sources := make(map[string]string)
	var paths []string
	for i := range leanMemoryPackages {
		name := fmt.Sprintf("mem%02d", i)
		var sb strings.Builder
		fmt.Fprintf(&sb, leanHeader, name)
		sb.WriteString(leanMemoryHeader)
		for _, f := range leanMemoryGenerate(uint64(i+1), leanMemoryPerPackage) {
			sb.WriteString(f.text)
			sb.WriteByte('\n')
			sources[name+"."+f.name] = f.text
		}
		pkgDir := filepath.Join(dir, "src", name)
		if err := os.MkdirAll(pkgDir, 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(filepath.Join(pkgDir, name+".go"), []byte(sb.String()), 0o644); err != nil {
			t.Fatal(err)
		}
		paths = append(paths, name)
	}
	var sb strings.Builder
	fmt.Fprintf(&sb, leanHeader, "memfixed")
	sb.WriteString(leanMemoryHeader)
	sb.WriteString(leanMemoryFixedSource)
	pkgDir := filepath.Join(dir, "src", "memfixed")
	if err := os.MkdirAll(pkgDir, 0o755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(pkgDir, "memfixed.go"), []byte(sb.String()), 0o644); err != nil {
		t.Fatal(err)
	}
	paths = append(paths, "memfixed")
	for _, name := range leanMemoryFixedNames {
		sources["memfixed."+name] = name
	}

	return sources, paths
}

// leanMemoryFixedNames are the functions of leanMemoryFixedSource.
var leanMemoryFixedNames = []string{
	"WholeLoad", "LaterBlock", "LoopLoads", "LoopLoad", "LoopLoadU", "BareEach", "EarlyLoad", "NoKill", "LoadCheck", "LoadOperand", "Restore", "StoreBack", "StoreBackNil", "StoredPhis", "SplitRounds", "PhiAfterStore", "PhiChain", "LoopPhi",
}

// leanMemoryCollect lists the programs the model can read, in a fixed order,
// and counts the others by reason.
func leanMemoryCollect(t *testing.T, sink *leanMemorySink, sources map[string]string, paths []string) ([]*leanMemoryCase, map[string]int) {
	t.Helper()
	var cases []*leanMemoryCase
	skipped := make(map[string]int)
	seen := make(map[string]bool)
	for _, path := range paths {
		pkg := sink.packages[path]
		if pkg == nil {
			t.Fatalf("the probe did not run on %s", path)
		}
		for _, r := range pkg.returns {
			seen[path+"."+r.fn] = true
			if r.prog == nil {
				skipped[r.skip]++
				continue
			}
			cases = append(cases, &leanMemoryCase{pkg: path, leanMemoryReturn: r})
		}
	}
	for name := range sources {
		if !seen[name] {
			t.Fatalf("the probe read no return of %s", name)
		}
	}

	return cases, skipped
}

// leanMemoryDeepen searches again, deeper, for the programs where the first
// search found no run for a program the rule reports. A run can need more
// visits than the first search follows.
func leanMemoryDeepen(t *testing.T, cases []*leanMemoryCase) {
	t.Helper()
	var again []*leanMemoryCase
	var requests []map[string]any
	for _, c := range cases {
		if c.reports && !c.found {
			again = append(again, c)
			requests = append(requests, map[string]any{"fn": "memory", "prog": c.prog, "depth": leanMemoryDeepDepth})
		}
	}
	if len(again) == 0 {
		return
	}
	for i, raw := range leanmodel.Ask(t, requests) {
		var a leanMemoryAnswer
		if err := json.Unmarshal(raw, &a); err != nil {
			t.Fatalf("the Lean model answered %s: %v", raw, err)
		}
		again[i].found = a.Found
	}
}

// leanMemoryAgree holds the analyzer to the Lean port of the rule, on every
// program, well formed or not.
func leanMemoryAgree(t *testing.T, cases []*leanMemoryCase, sources map[string]string) {
	t.Helper()
	mismatches := 0
	for _, c := range cases {
		if c.analyzer == c.reports {
			continue
		}
		mismatches++
		if mismatches <= 5 {
			prog, _ := json.Marshal(c.prog)
			t.Errorf("%s.%s, line %d: the analyzer reports return-nil %v, the Lean model %v (wf %v)\n%s\n%s",
				c.pkg, c.fn, c.line, c.analyzer, c.reports, c.wf, sources[c.pkg+"."+c.fn], prog)
		}
	}
	if mismatches > 0 {
		t.Errorf("%d of %d programs differ", mismatches, len(cases))
	}
}

// leanMemoryExact holds the rule to the runs on the programs that pass
// Prog.wf: it reports a return exactly when the search finds a run that
// returns the pair. A run found that the rule does not report is a miss
// whatever the depth. A report with no run in the deeper search is a false
// positive of the rule, or a run longer than the search.
func leanMemoryExact(t *testing.T, cases []*leanMemoryCase, sources map[string]string) {
	t.Helper()
	bad := 0
	for _, c := range cases {
		if !c.wf || c.reports == c.found {
			continue
		}
		bad++
		if bad <= 5 {
			prog, _ := json.Marshal(c.prog)
			t.Errorf("%s.%s, line %d: well formed, the rule reports %v, a run returns the pair: %v\n%s\n%s",
				c.pkg, c.fn, c.line, c.reports, c.found, sources[c.pkg+"."+c.fn], prog)
		}
	}
	if bad > 0 {
		t.Errorf("%d programs that pass Prog.wf are not exact", bad)
	}
}

// leanMemoryClauses holds Prog.wf to a second reading of the same clauses, made
// in Go from the program, and holds the clauses about go/ssa to the real SSA:
// every program read from real SSA has them.
func leanMemoryClauses(t *testing.T, cases []*leanMemoryCase, sources map[string]string) {
	t.Helper()
	ssaClauses := []string{"shape", "placed", "alloc"}
	wrong := 0
	for _, c := range cases {
		mine := c.prog.clauses()
		for _, name := range ssaClauses {
			mine[name] = true
		}
		for name, ok := range mine {
			if got, found := c.parts[name]; !found || got != ok {
				wrong++
				if wrong <= 5 {
					prog, _ := json.Marshal(c.prog)
					t.Errorf("%s.%s, line %d: the clause %q is %v in Lean, %v in Go\n%s\n%s",
						c.pkg, c.fn, c.line, name, got, ok, sources[c.pkg+"."+c.fn], prog)
				}
			}
		}
	}
	if wrong > 0 {
		t.Errorf("%d clauses differ between Lean and Go", wrong)
	}
}

// leanMemoryFixedWant is what the Lean model must say of a fixed program, and
// so what the theorem of Counter.lean says. fails names the clause that the
// program breaks, if any.
type leanMemoryFixedWant struct {
	fails   string
	reports bool
	found   bool
}

// leanMemoryFixedWants has an entry for each function of leanMemoryFixedSource.
var leanMemoryFixedWants = map[string]leanMemoryFixedWant{
	"WholeLoad":     {"", false, false},
	"LaterBlock":    {"", false, false},
	"LoopLoads":     {"", false, false},
	"LoopLoad":      {"", true, true},
	"LoopLoadU":     {"", true, true},
	"BareEach":      {"", false, false},
	"EarlyLoad":     {"", true, true},
	"NoKill":        {"", false, false},
	"LoadCheck":     {"deadCheck", true, false},
	"LoadOperand":   {"loadOperand", true, false},
	"Restore":       {"constOps,loadOperand", true, false},
	"StoreBack":     {"constOps,loadOperand", false, false},
	"StoreBackNil":  {"constOps,loadOperand", true, true},
	"StoredPhis":    {"constOps", true, false},
	"SplitRounds":   {"constOps,phiAfterStore", true, true},
	"PhiAfterStore": {"constOps,phiAfterStore", true, false},
	"PhiChain":      {"phiAfterStore", true, false},
	"LoopPhi":       {"phiAfterStore", true, false},
}

// leanMemoryFixedCases holds each program of Counter.lean, written as Go, to the
// verdict its theorem gives: the rule, the clause it breaks, and whether a
// run returns the pair.
func leanMemoryFixedCases(t *testing.T, cases []*leanMemoryCase) {
	t.Helper()
	found := make(map[string]int)
	for _, c := range cases {
		if c.pkg != "memfixed" {
			continue
		}
		found[c.fn]++
		want, ok := leanMemoryFixedWants[c.fn]
		if !ok {
			t.Errorf("memfixed.%s has no expectation", c.fn)
			continue
		}
		if c.analyzer != want.reports || c.reports != want.reports || c.found != want.found {
			t.Errorf("%s: the analyzer reports %v, the Lean model %v, a run returns the pair: %v; want %v and %v",
				c.fn, c.analyzer, c.reports, c.found, want.reports, want.found)
		}
		var failing []string
		for _, name := range slices.Sorted(maps.Keys(c.parts)) {
			if !c.parts[name] {
				failing = append(failing, name)
			}
		}
		if strings.Join(failing, ",") != want.fails {
			t.Errorf("%s: clauses that fail: %v, want %q", c.fn, failing, want.fails)
		}
		prog, _ := json.Marshal(c.prog)
		t.Logf("%s, as the model reads it: %s", c.fn, prog)
	}
	for _, name := range leanMemoryFixedNames {
		if found[name] != 1 {
			t.Errorf("the Lean model judged %d returns of %s, want 1", found[name], name)
		}
	}
}
