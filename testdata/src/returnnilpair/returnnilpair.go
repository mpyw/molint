// Package returnnilpair covers return-nil in functions whose last result is
// an error or a bool, and the pairing of φ edges.
package returnnilpair

import (
	"errors"
	"fmt"
)

type T struct{ N int }

var errX = errors.New("x")

func get() *T             { return &T{} }
func getErr() (*T, error) { return &T{}, nil }
func mayFail() error      { return nil }
func cond() bool          { return true }
func log()                {}
func cleanup()            {}

// ===== Last result is error =====

func NilNil() (*T, error) {
	return nil, nil // want `^NilNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: the error is not nil.
func NilErr() (*T, error) {
	return nil, errX
}

// Not reported: the error is a call's result.
func NilNewErr() (*T, error) {
	return nil, fmt.Errorf("x: %d", 1)
}

// Not reported: the error is a call's result, even if it may be nil.
func NilCallErr() (*T, error) {
	return nil, mayFail()
}

// Not reported: the error is a parameter.
func NilParamErr(err error) (*T, error) {
	return nil, err
}

// Not reported: the pointer is not nil.
func ValueNil() (*T, error) {
	return &T{}, nil
}

func NilVarErr() (*T, error) {
	var err error
	return nil, err // want `^NilVarErr returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: the common check returns the error on its non-nil edge.
func CheckedErr() (*T, error) {
	err := mayFail()
	if err != nil {
		return nil, err
	}
	return &T{}, nil
}

func CheckedErrWrongWay() (*T, error) {
	err := mayFail()
	if err == nil {
		return nil, err // want `^CheckedErrWrongWay returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
	}
	return &T{}, nil
}

type MyErr struct{}

func (*MyErr) Error() string { return "my" }

// Not reported: a nil *MyErr in an error is a non-nil interface; it is not a
// nil value.
func NilTypedErr() (*T, error) {
	var e *MyErr
	return nil, e
}

// Not reported: return f() passes another call's results.
func ReturnCall() (*T, error) {
	return getErr()
}

// An alias of error is identical to error.
type AliasErr = error

func NilAliasErr() (*T, AliasErr) {
	return nil, nil // want `^NilAliasErr returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// A named interface is not identical to error: the function has no trailing
// error, so the nil pointer is always reported.
type NamedErr interface{ Error() string }

func NilNamedErr() (*T, NamedErr) {
	return nil, errX // want `^NilNamedErr returns a nil \*T; return mo\.Option\[\*T\] instead \[return-nil\]$`
}

// An error that is not last does not count.
func ErrorNotLast() (*T, error, int) {
	return nil, errX, 0 // want `^ErrorNotLast returns a nil \*T; return mo\.Option\[\*T\] instead \[return-nil\]$`
}

func TwoPointersNilErr() (*T, *T, error) {
	return &T{}, nil, nil // want `^TwoPointersNilErr returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: with a non-nil error, neither nil pointer is reported.
func TwoPointersErr() (*T, *T, error) {
	return nil, nil, errX
}

// ===== φ pairing with error =====

// Not reported: each edge brings a non-nil pointer or a non-nil error.
func PairIfElse(b bool) (*T, error) {
	var u *T
	var err error
	if b {
		u = get()
	} else {
		err = errX
	}
	return u, err
}

func PairMissingErr(b bool) (*T, error) {
	var u *T
	var err error
	if b {
		u = get()
	} else {
		log()
	}
	return u, err // want `^PairMissingErr returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

func PairCrossed(b bool) (*T, error) {
	var u *T
	var err error
	if b {
		u = get()
		err = errX
	}
	return u, err // want `^PairCrossed returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: a switch whose every edge pairs correctly.
func PairSwitch(k int) (*T, error) {
	var u *T
	var err error
	switch k {
	case 0:
		u = get()
	case 1:
		u = &T{}
	default:
		err = errX
	}
	return u, err
}

func PairSwitchMissing(k int) (*T, error) {
	var u *T
	var err error
	switch k {
	case 0:
		u = get()
	case 1:
		err = errX
	}
	return u, err // want `^PairSwitchMissing returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: nested ifs with empty joins merge into one block of φs,
// and each edge pairs correctly.
func PairNested(a, b bool) (*T, error) {
	var u *T
	var err error
	if a {
		if b {
			u = get()
		} else {
			err = errX
		}
	} else {
		err = errX
	}
	return u, err
}

// Not reported: the inner join is not empty, so its φs stay in their own
// block; pairing recurses into them along the same edge.
func PairNestedNonEmptyJoin(a, b bool) (*T, error) {
	var u *T
	var err error
	if a {
		if b {
			u = get()
		} else {
			err = errX
		}
		log()
	} else {
		err = errX
	}
	return u, err
}

func PairNestedNonEmptyJoinMissing(a, b bool) (*T, error) {
	var u *T
	var err error
	if a {
		if b {
			u = get()
		}
		log()
	} else {
		err = errX
	}
	return u, err // want `^PairNestedNonEmptyJoinMissing returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: a loop that ends with either a value or an error.
func PairLoop(xs []*T) (*T, error) {
	var u *T
	var err error
	for _, x := range xs {
		if x != nil {
			u = x
			break
		}
	}
	if u == nil {
		err = errX
	}
	return u, err
}

// Not reported: named results set on each path before a bare return.
func PairNamed(b bool) (u *T, err error) {
	if b {
		u = get()
	} else {
		err = errX
	}
	return
}

func PairNamedBare() (u *T, err error) {
	return // want `^PairNamedBare returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: two bare returns, each with one of the two set.
func PairNamedTwoReturns(b bool) (u *T, err error) {
	if b {
		u = get()
		return
	}
	err = errX
	return
}

// Not reported: with a defer, the stores on the way to the return pair up
// along each path.
func PairDefer(b bool) (u *T, err error) {
	defer cleanup()
	if b {
		u = get()
	} else {
		err = errX
	}
	return
}

func PairDeferNil() (*T, error) {
	defer cleanup()
	return nil, nil // want `^PairDeferNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: with a defer, a nil pointer with an error.
func PairDeferErr() (*T, error) {
	defer cleanup()
	return nil, errX
}

// A return with operands is judged on the values it stores, whatever
// captures the results.
func PairDeferCaptured() (u *T, err error) {
	defer func() {
		if err == nil && u == nil {
			err = errX
		}
	}()
	return nil, nil // want `^PairDeferCaptured returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// The recover pattern: the deferred literal stores into err, but the return
// has operands.
func PairRecover() (u *T, err error) {
	defer func() {
		if recover() != nil {
			err = errX
		}
	}()
	return nil, nil // want `^PairRecover returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// A deferred literal that only loads err does not stop a bare return from
// following the stores: on the path where c is false, both stay nil.
func PairDeferLogBare(c bool) (u *T, err error) {
	defer func() {
		if err != nil {
			log()
		}
	}()
	if c {
		u = get()
	}
	return // want `^PairDeferLogBare returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: the same literal, with each path pairing correctly.
func PairDeferLogBarePaired(c bool) (u *T, err error) {
	defer func() {
		if err != nil {
			log()
		}
	}()
	if c {
		u = get()
	} else {
		err = errX
	}
	return
}

// Not reported: a deferred literal that stores into err stops a bare return
// from following it.
func PairDeferStoringBare() (u *T, err error) {
	defer func() {
		if u == nil {
			err = errX
		}
	}()
	return
}

// ===== Last result is bool =====

func NilTrue() (*T, bool) { // want `^NilTrue reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	return nil, true // want `^NilTrue returns a nil \*T with ok true; return mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported by return-nil: return-bool reports the signature.
func NilFalse() (*T, bool) { // want `^NilFalse reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	return nil, false
}

// Not reported by return-nil: the bool is not the constant true.
func NilParamBool(ok bool) (*T, bool) { // want `^NilParamBool reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	return nil, ok
}

// Not reported by return-nil: the bool is a call's result.
func NilCallBool() (*T, bool) { // want `^NilCallBool reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	return nil, cond()
}

// Not reported by return-nil: each edge pairs nil with false.
func PairBool(b bool) (*T, bool) { // want `^PairBool reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	var u *T
	ok := false
	if b {
		u = get()
		ok = true
	}
	return u, ok
}

func PairBoolAlwaysTrue(b bool) (*T, bool) { // want `^PairBoolAlwaysTrue reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	var u *T
	ok := true
	if b {
		u = get()
	}
	return u, ok // want `^PairBoolAlwaysTrue returns a nil \*T with ok true; return mo\.Option\[\*T\] \[return-nil\]$`
}

func PairBoolCrossed(b bool) (*T, bool) { // want `^PairBoolCrossed reports absence with a trailing bool; return mo\.Option\[\*T\] instead \[return-bool\]$`
	var u *T
	ok := true
	if b {
		u = get()
		ok = false
	}
	return u, ok // want `^PairBoolCrossed returns a nil \*T with ok true; return mo\.Option\[\*T\] \[return-nil\]$`
}

// A named bool is not bool: the function has no trailing bool, so the nil
// pointer is always reported, and return-bool does not report it.
type MyBool bool

func NilMyBool() (*T, MyBool) {
	return nil, false // want `^NilMyBool returns a nil \*T; return mo\.Option\[\*T\] instead \[return-nil\]$`
}

// ===== Loops =====

// Not reported: a round sets a value, sets an error, or leaves the pair as
// it was, and the pair goes round the loop together.
func PairAroundLoop(n int) (*T, error) {
	u, err := get(), error(nil)
	for i := range n {
		switch i % 3 {
		case 0:
			u, err = get(), nil
		case 1:
			u, err = nil, errX
		}
	}
	return u, err
}

// Not reported: with a defer, a bare return pairs the stores round a loop,
// including a round that stores nothing.
func PairDeferLoop(n int) (u *T, err error) {
	defer cleanup()
	u = get()
	for i := range n {
		switch i % 3 {
		case 0:
			u, err = get(), nil
		case 1:
			u, err = nil, errX
		}
	}
	return
}

// The same loop, starting from a pair that is nil with a nil error.
func PairDeferLoopNil(n int) (u *T, err error) {
	defer cleanup()
	for i := range n {
		switch i % 3 {
		case 0:
			u, err = get(), nil
		case 1:
			u, err = nil, errX
		}
	}
	return // want `^PairDeferLoopNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// One round sets the pointer to nil, and another the error.
func PairTwoRounds(b bool) (*T, error) {
	u, err := &T{}, errX
	for cond() {
		if b {
			u = nil
		} else {
			err = nil
		}
	}
	return u, err // want `^PairTwoRounds returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

type C struct{ m map[string]*T }

func (*C) lock() {}

// Not reported: the lifted error and the result variable, which the defer
// keeps in memory, pair up along each edge into the join.
func (c *C) Get(k string) (v *T, err error) {
	defer c.lock()
	var e error
	if x, ok := c.m[k]; ok {
		v = x
	} else {
		e = errX
	}
	return v, e
}

// The same join, with an edge that sets neither.
func (c *C) GetMissing(k string) (v *T, err error) {
	defer c.lock()
	var e error
	if x, ok := c.m[k]; ok {
		v = x
	} else if k == "" {
		e = errX
	}
	return v, e // want `^\(\*C\)\.GetMissing returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: the values stored before a bare return are φs, and they
// pair up along each edge.
func PairStoredPhis(b bool) (u *T, err error) {
	defer cleanup()
	var x *T
	var e error
	if b {
		x, e = nil, errX
	} else {
		x, e = get(), nil
	}
	u, err = x, e
	return
}

// The same, with an edge that brings neither.
func PairStoredPhisMissing(b, c bool) (u *T, err error) {
	defer cleanup()
	var x *T
	var e error
	if b {
		x, e = nil, errX
	} else if c {
		x, e = get(), nil
	}
	u, err = x, e
	return // want `^PairStoredPhisMissing returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

func get2() *T { return &T{} }

// A φ checked to be nil at the return is nil there, along each edge that
// brings a value that can be nil.
func PairCheckedNilPhi(c bool) (*T, error) {
	x := get()
	if c {
		x = get2()
	}
	if x == nil {
		return x, nil // want `^PairCheckedNilPhi returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
	}
	return x, nil
}

// Not reported: the pointer is made in the block of the error's φ, after
// the join, so it is the same along every edge.
func PairMadeAfterJoin(c bool) (*T, error) {
	var err error
	if c {
		err = errX
	}
	return get(), err
}

// Not reported: u == nil holds only on the edge that brings nil, and there
// the error is errX. On the edge that brings &T{}, the check cannot succeed.
func PairCheckedNilAcrossEdges(c bool) (*T, error) {
	u, err := &T{}, error(nil)
	if c {
		u, err = nil, errX
	}
	if u == nil {
		return u, err
	}
	return &T{}, errX
}

// Not reported: the same, with the edges into the loop's header.
func PairCheckedNilAcrossRounds(xs []int) (*T, error) {
	u, err := &T{}, error(nil)
	for range xs {
		u, err = nil, errX
	}
	if u == nil {
		return u, err
	}
	return &T{}, errX
}

// The same, with an edge that brings a call's result: the check makes it
// nil there, beside the nil error.
func PairCheckedNilCallEdge(c bool) (*T, error) {
	u, err := get(), error(nil)
	if c {
		u, err = nil, errX
	}
	if u == nil {
		return u, err // want `^PairCheckedNilCallEdge returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
	}
	return &T{}, errX
}

type errT struct{}

func (errT) Error() string { return "t" }

// Not reported: err == nil holds only on the edge that brings nil, and there
// the pointer is &T{}. An error made from a value of a concrete type is
// never nil.
func PairCheckedErrAcrossEdges(c bool) (*T, error) {
	u, err := (*T)(nil), error(errT{})
	if c {
		u, err = &T{}, nil
	}
	if err == nil {
		return u, err
	}
	return &T{}, errX
}

// The same with errX, a variable that may hold nil for all the rule knows:
// the check makes it nil on its edge, beside the nil pointer.
func PairCheckedErrVarAcrossEdges(c bool) (*T, error) {
	u, err := (*T)(nil), errX
	if c {
		u, err = &T{}, nil
	}
	if err == nil {
		return u, err // want `^PairCheckedErrVarAcrossEdges returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
	}
	return &T{}, errX
}

// The error is loaded before the pointer is set to nil, and both loads are
// paired along each path back to their own stores: e holds err's zero.
func PairLoadBeforeStore() (*T, error) {
	p := &T{}
	var err error
	f := func() { _, _ = p, err }
	f()
	e := err
	p = nil
	return p, e // want `^PairLoadBeforeStore returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: e is loaded before err is set to nil, so e is errX on every
// path.
func PairLoadInEarlierBlock(c bool) (*T, error) {
	var p *T
	err := errX
	f := func() { _, _ = p, err }
	f()
	e := err
	if c {
		err = nil
	}
	return p, e
}

// Not reported: x and e are loaded on separate branches, and stored into
// the results there. Along every path through both loads, x is nil only
// with e as errX.
func PairLoadsOnBranches(a, b, c bool) (u *T, err error) {
	defer cleanup()
	x, e := (*T)(nil), errX
	f := func() { _, _ = x, e }
	f()
	if c {
		x, e = get(), nil
	}
	u, err = get(), errX
	if a {
		u = x
	}
	if b {
		err = e
	}
	return
}

// Not reported: u, which a literal keeps in memory, is loaded in a block
// after the join of err's φ. Along each edge into the join, the load reads
// the stores reaching that edge, so u is nil only beside errX.
func PairLoadAfterJoin(c bool) (*T, error) {
	var u *T
	f := func() { _ = u }
	f()
	var err error
	if c {
		u = get()
	} else {
		err = errX
	}
	if cond() {
		log()
	}
	return u, err
}

// The same with an edge that sets neither.
func PairLoadAfterJoinMissing(b, c bool) (*T, error) {
	var u *T
	f := func() { _ = u }
	f()
	var err error
	if b {
		u = get()
	} else if c {
		err = errX
	}
	if cond() {
		log()
	}
	return u, err // want `^PairLoadAfterJoinMissing returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: a store after the join, on the way to the load, is read on
// its own path, and brings get2(). u is nil only on the edge where err is
// errX.
func PairLoadAfterJoinStore(c bool) (*T, error) {
	var u *T
	f := func() { _ = u }
	f()
	err := errX
	if c {
		u = get()
		err = nil
	}
	if cond() {
		u = get2()
	}
	return u, err
}

// The same store after the join, where an edge brings a nil error.
func PairLoadAfterJoinStoreNil(c bool) (*T, error) {
	u := get()
	f := func() { _ = u }
	f()
	var err error
	if c {
		err = errX
	}
	if cond() {
		u = nil
	}
	return u, err // want `^PairLoadAfterJoinStoreNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// ===== Values of different visits =====

type E struct{}

func (*E) Error() string { return "e" }

// Not reported: the deferred literal keeps u and s in memory, and a loop
// loads u and stores it back. The stores that reach the load include the
// store-back, whose value is the load itself. Issue #61.
func PairStoreBackInLoop() (u *T, s error) {
	defer func() { _, _ = u, s }()
	u = &T{}
	for cond() {
		x := u
		u = x
	}
	return
}

// The same with u nil before the loop: the store-back keeps the nil.
func PairStoreBackInLoopNil() (u *T, s error) {
	defer func() { _, _ = u, s }()
	for cond() {
		x := u
		u = x
	}
	return // want `^PairStoreBackInLoopNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Not reported: both results are stored back in the loop, so pairing the
// two loads meets the same pair of loads again. Issue #61.
func PairStoreBackBothInLoop() (u *T, s error) {
	defer func() { _, _ = u, s }()
	u = &T{}
	for cond() {
		x, y := u, s
		u, s = x, y
	}
	return
}

// The same with u nil before the loop.
func PairStoreBackBothInLoopNil() (u *T, s error) {
	defer func() { _, _ = u, s }()
	for cond() {
		x, y := u, s
		u, s = x, y
	}
	return // want `^PairStoreBackBothInLoopNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// A known false report, issue #65: x is a φ of the join after the loop and e
// a φ of the loop header. Where x is nil, the loop ran and e is &E{}, so no
// run returns (nil, nil). The rule pairs x with the e of another round.
func PairPhisOfTwoBlocks(b bool) (*T, error) {
	x, e := &T{}, error(nil)
	for cond() {
		x, e = nil, &E{}
	}
	if b {
		x = &T{}
	}
	return x, e // want `^PairPhisOfTwoBlocks returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// The same known false report, with the two φs stored into the named results.
func PairStoredPhisOfTwoBlocks(b bool) (u *T, s error) {
	defer func() { _, _ = u, s }()
	x, e := &T{}, error(nil)
	for cond() {
		x, e = nil, &E{}
	}
	if b {
		x = &T{}
	}
	u, s = x, e
	return // want `^PairStoredPhisOfTwoBlocks returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Reported: the loop body sets x to nil with a nil error.
func PairPhisOfTwoBlocksNil(b bool) (*T, error) {
	x, e := &T{}, error(nil)
	for cond() {
		x, e = nil, nil
	}
	if b {
		x = &T{}
	}
	return x, e // want `^PairPhisOfTwoBlocksNil returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

func c1() bool { return true }
func c2() bool { return true }

// Reported: u and s are stored in different rounds. A run with c1 in round
// one stores the nil x into u, and a run with c2 in round two stores the
// nil e into s. The check on e in round one says nothing of the e that s
// gets in round two.
func Split() (u *T, s error) {
	defer func() { _, _ = u, s }()
	u, s = &T{}, &E{}
	e := error(&E{})
	for cond() {
		x := &T{}
		if e != nil {
			x = nil
		}
		if c1() {
			u = x
		}
		if c2() {
			s = e
		}
		e = nil
	}
	return // want `^Split returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
}

// Reported: f keeps s in memory, and p is a φ of the loop header. Round one
// stores &E{} into s and sets p to nil. Round two stores a nil y into s and
// returns the p of round one with it. A fix of issue #65 must still report it.
func Rounds() (*T, error) {
	var s error
	f := func() { _ = s }
	f()
	p := &T{}
	for cond() {
		var y error
		if cond() {
			y = &E{}
		}
		s = y
		if cond() {
			return p, s // want `^Rounds returns a nil \*T with a nil error; return an error, or mo\.Option\[\*T\] \[return-nil\]$`
		}
		var q *T
		if y == nil {
			q = &T{}
		}
		p = q
	}
	return &T{}, nil
}
