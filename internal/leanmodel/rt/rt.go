//go:build leanmodel

// Package rt is what the generated programs of the oracle run on. It is not
// linked into molint: the differential tests copy this file into a module of
// their own, together with generated functions, and build and run that.
//
// A generated function calls cond(), f() and the like, whose values the
// analyzer cannot see. Here each call is a choice. Explore runs a function
// once for every sequence of choices, depth first, and records the values
// that each return statement hands back. The Lean model says which values a
// run can hand back, and the test holds the two sets together.
//
//declscope:ignore overexported // the generated programs import rt from a module of their own and call these
package rt

import (
	"encoding/json"
	"fmt"
	"os"
	"runtime"
	"sort"
)

// Kind says what a choice is about, so that a run knows when a value from
// outside was the bad one (a nil pointer, a nil error, `true` for a bool).
type Kind uint8

const (
	// Ctl is a branch that no value depends on.
	Ctl Kind = iota
	// Ptr is a pointer or a Result from outside.
	Ptr
	// Sec is a second result from outside.
	Sec
)

// Obs is what one run handed back at a return.
type Obs struct {
	// Ret is the line of the return statement, counted from the first line
	// of its function.
	Ret int `json:"ret"`
	// Nil is whether the first result is the zero value: a nil pointer, or
	// the zero Result.
	Nil bool `json:"nil"`
	// Bad is whether the second result is bad: a nil error, or `true`.
	Bad bool `json:"bad"`
	// TaintP and TaintS are whether the run took a bad value from outside for
	// a first or a second result. A run with neither returns a bad value only
	// if it came from a constant.
	TaintP bool `json:"taintP"`
	TaintS bool `json:"taintS"`
}

// Report is what Explore found of one function.
type Report struct {
	Fn string `json:"fn"`
	// Runs is how many runs finished, and Cut how many ran out of calls.
	Runs int `json:"runs"`
	Cut  int `json:"cut"`
	// Obs holds each distinct observation once.
	Obs []Obs `json:"obs"`
	// Reads holds each distinct read once, for a function that ExploreEsc
	// ran.
	Reads []Read `json:"reads,omitempty"`
}

// Read is what one run saw of the variable r at one read of it, as the model
// of result-zero after the address escapes says it (proof/Molint/
// ResultZeroEscape/Run.lean). The harness keeps Src, SrcOut and Quiet, and Zero
// is the value the read really got.
type Read struct {
	// Line is the line of the read, counted from the line of the function.
	Line int `json:"line"`
	// Zero is whether r held the zero value.
	Zero bool `json:"zero"`
	// Src is the line of the store that wrote what r holds, or 0 when code
	// wrote it, or nothing has.
	Src int `json:"src"`
	// SrcOut is whether the address of r was out when that store ran.
	SrcOut bool `json:"srcOut"`
	// Quiet is whether no code has run since that store.
	Quiet bool `json:"quiet"`
}

type run struct {
	script []byte
	taken  []byte
	// calls counts the calls that a budget covers.
	calls, limit   int
	taintP, taintS bool
	done           bool
	got            *Obs
	// base is the line of the function, which a line is counted from.
	base int
	// src, srcOut and quiet are what the model's state says of r, and reads
	// holds what the runs saw of it, all of them together.
	src           int
	srcOut, quiet bool
	reads         map[Read]bool
}

var cur *run

type budget struct{}

func (r *run) choose(counted bool, k Kind) bool {
	if r.done {
		return false
	}
	if counted {
		r.calls++
		if r.calls > r.limit {
			panic(budget{})
		}
	}
	var c byte
	if i := len(r.taken); i < len(r.script) {
		c = r.script[i]
	}
	r.taken = append(r.taken, c)
	if c == 0 {
		return false
	}
	switch k {
	case Ptr:
		r.taintP = true
	case Sec:
		r.taintS = true
	case Ctl:
	}

	return true
}

// Cond is a branch that the program takes either way. It counts against the
// budget.
func Cond() bool { return cur.choose(true, Ctl) }

// Out is a call's result that the analyzer cannot see into. It is the bad
// value when it returns true. It counts against the budget.
func Out(k Kind) bool { return cur.choose(true, k) }

// In is an argument. It is the bad value when it returns true. It does not
// count against the budget.
func In(k Kind) bool { return cur.choose(false, k) }

// Observe records what a return hands back, and ends the run's choices: what
// a deferred call does afterwards is not what the return gave.
func Observe(ret int, isNil, bad bool) {
	r := cur
	if r.done {
		return
	}
	r.done = true
	r.got = &Obs{Ret: ret, Nil: isNil, Bad: bad, TaintP: r.taintP, TaintS: r.taintS}
}

// Explore runs body once for every sequence of choices that fits in limit
// calls, and reports what each run handed back. A run with more calls than
// the limit is cut.
func Explore(fn string, limit int, body func()) Report {
	rep := Report{Fn: fn}
	seen := make(map[Obs]bool)
	rep.Runs, rep.Cut = explore(limit, 0, nil, body, func(r *run) {
		if r.got == nil {
			panic(fmt.Sprintf("%s returned without a record of its return", fn))
		}
		seen[*r.got] = true
	})
	for o := range seen {
		rep.Obs = append(rep.Obs, o)
	}
	sort.Slice(rep.Obs, func(i, j int) bool { return less(rep.Obs[i], rep.Obs[j]) })

	return rep
}

// explore runs body once for every sequence of choices that fits in limit
// calls. finished is told of each run that ended before the limit. It returns
// how many runs finished and how many were cut.
func explore(limit, base int, reads map[Read]bool, body func(), finished func(*run)) (runs, cut int) {
	stack := [][]byte{nil}
	for len(stack) > 0 {
		script := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		r := &run{script: script, limit: limit, base: base, quiet: true, reads: reads}
		cur = r
		cutShort := runOne(body)
		cur = nil
		// Every choice past the script has the other value to try.
		for i := len(script); i < len(r.taken); i++ {
			next := append(append([]byte(nil), r.taken[:i]...), 1)
			stack = append(stack, next)
		}
		if cutShort {
			cut++

			continue
		}
		runs++
		finished(r)
	}

	return runs, cut
}

// ExploreEsc runs body as Explore does, for a function of the oracle of
// result-zero after the address escapes. Such a function records what it
// sees of r at each read (Seen), and the runs that were cut keep what they
// saw before. base is the line of the function in its file.
func ExploreEsc(fn string, limit, base int, body func()) Report {
	rep := Report{Fn: fn}
	reads := make(map[Read]bool)
	rep.Runs, rep.Cut = explore(limit, base, reads, body, func(*run) {})
	for rd := range reads {
		rep.Reads = append(rep.Reads, rd)
	}
	sort.Slice(rep.Reads, func(i, j int) bool {
		a, b := rep.Reads[i], rep.Reads[j]
		if a.Line != b.Line {
			return a.Line < b.Line
		}
		if a.Src != b.Src {
			return a.Src < b.Src
		}

		return fmt.Sprint(a) < fmt.Sprint(b)
	})

	return rep
}

// Alloc is the allocation of r: nothing wrote it yet, and the address is not
// out.
func Alloc() {
	r := cur
	r.src, r.srcOut, r.quiet = 0, false, true
}

// Store is a store into r, at the line of the call. out is whether the
// address of r is out when it runs.
func Store(out bool) {
	r := cur
	r.src, r.srcOut, r.quiet = line(2)-r.base, out, true
}

// Wrote is code writing r through its address.
func Wrote() { cur.src = 0 }

// Code is code that may run other code, and so may write r.
func Code() { cur.quiet = false }

// Tick is a call that makes no choice, since nothing can write r yet. It
// counts against the budget as a choice does.
func Tick() {
	r := cur
	r.calls++
	if r.calls > r.limit {
		panic(budget{})
	}
}

// Seen is a read of r at the line of the call, of the value v: it records
// what the run has seen of r, and gives v back.
func Seen[T comparable](v T) T {
	r := cur
	var zero T
	r.reads[Read{Line: line(2) - r.base, Zero: v == zero, Src: r.src, SrcOut: r.srcOut, Quiet: r.quiet}] = true

	return v
}

// line is the line of the code that called the function that called it, skip
// frames up.
func line(skip int) int {
	_, _, n, _ := runtime.Caller(skip)

	return n
}

func runOne(body func()) (cutShort bool) {
	defer func() {
		if v := recover(); v != nil {
			if _, ok := v.(budget); !ok {
				panic(v)
			}
			cutShort = true
		}
	}()
	body()

	return false
}

func less(a, b Obs) bool {
	if a.Ret != b.Ret {
		return a.Ret < b.Ret
	}
	key := func(o Obs) int {
		n := 0
		for _, v := range []bool{o.Nil, o.Bad, o.TaintP, o.TaintS} {
			n *= 2
			if v {
				n++
			}
		}

		return n
	}

	return key(a) < key(b)
}

// Print writes each report as one line of JSON.
func Print(reports ...Report) {
	enc := json.NewEncoder(os.Stdout)
	for _, r := range reports {
		if err := enc.Encode(r); err != nil {
			panic(err)
		}
	}
}
