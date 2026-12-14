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
package rt

import (
	"encoding/json"
	"fmt"
	"os"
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
}

type run struct {
	script []byte
	taken  []byte
	// calls counts the calls that a budget covers.
	calls, limit   int
	taintP, taintS bool
	done           bool
	got            *Obs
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
	stack := [][]byte{nil}
	for len(stack) > 0 {
		script := stack[len(stack)-1]
		stack = stack[:len(stack)-1]
		r := &run{script: script, limit: limit}
		cur = r
		cutShort := runOne(body)
		cur = nil
		// Every choice past the script has the other value to try.
		for i := len(script); i < len(r.taken); i++ {
			next := append(append([]byte(nil), r.taken[:i]...), 1)
			stack = append(stack, next)
		}
		switch {
		case cutShort:
			rep.Cut++
		case r.got == nil:
			panic(fmt.Sprintf("%s returned without a record of its return", fn))
		default:
			rep.Runs++
			seen[*r.got] = true
		}
	}
	for o := range seen {
		rep.Obs = append(rep.Obs, o)
	}
	sort.Slice(rep.Obs, func(i, j int) bool { return less(rep.Obs[i], rep.Obs[j]) })

	return rep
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
