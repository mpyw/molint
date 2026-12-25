// Package resultzero covers result-zero: the kinds of zero mo.Result, every
// use, and what is not a use.
package resultzero

import (
	"encoding/json"
	"errors"

	"github.com/samber/mo"
)

type T struct{ N int }

var errX = errors.New("x")

func compute() mo.Result[int] { return mo.Ok(1) }
func consume(mo.Result[int])  {}
func decode(*mo.Result[int])  {}
func cond() bool              { return true }
func cleanup()                {}
func use(...any)              {}

// ===== The zero constant =====

func ReturnLiteral() mo.Result[int] {
	return mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func ReturnVar() mo.Result[int] {
	var r mo.Result[int]
	return r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func ReturnPointerResult() mo.Result[*T] {
	return mo.Result[*T]{} // want `^a zero mo\.Result\[\*T\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the variable is overwritten before its use.
func Overwritten() mo.Result[int] {
	var r mo.Result[int]
	r = mo.Ok(1)
	return r
}

// Not reported: overwritten with a call's result.
func OverwrittenByCall() mo.Result[int] {
	r := mo.Result[int]{}
	r = compute()
	return r
}

// Not reported: built with mo.Ok and mo.Err.
func Built(c bool) mo.Result[int] {
	if c {
		return mo.Ok(1)
	}
	return mo.Err[int](errX)
}

// Not reported: a zero mo.Option is None, which is fine.
func ZeroOption() mo.Option[int] {
	return mo.Option[int]{}
}

// Not reported: the named result is set before the bare return.
func NamedSet() (r mo.Result[int]) {
	r = mo.Ok(1)
	return
}

func NamedBare() (r mo.Result[int]) {
	return // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// ===== φ =====

func PhiIf(c bool) mo.Result[int] {
	var r mo.Result[int]
	if c {
		r = mo.Ok(1)
	}
	return r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: both edges are built.
func PhiIfElse(c bool) mo.Result[int] {
	var r mo.Result[int]
	if c {
		r = mo.Ok(1)
	} else {
		r = mo.Err[int](errX)
	}
	return r
}

func PhiSwitch(k int) mo.Result[int] {
	var r mo.Result[int]
	switch k {
	case 0:
		r = mo.Ok(0)
	case 1:
		r = mo.Err[int](errX)
	}
	return r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func PhiLoop(xs []int) mo.Result[int] {
	var r mo.Result[int]
	for _, x := range xs {
		if x > 0 {
			r = mo.Ok(x)
			break
		}
	}
	return r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the loop starts from a built value.
func PhiLoopBuilt(xs []int) mo.Result[int] {
	r := mo.Err[int](errX)
	for _, x := range xs {
		if x > 0 {
			r = mo.Ok(x)
			break
		}
	}
	return r
}

// ===== Loads of a local that is not lifted =====

// One report per return: the store the return makes into its result
// variable is not a use.
func DeferZero() mo.Result[int] {
	defer cleanup()
	return mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: with a defer, the stored value is built.
func DeferBuilt() mo.Result[int] {
	defer cleanup()
	return mo.Ok(1)
}

func DeferNamedBare(c bool) (r mo.Result[int]) {
	defer cleanup()
	if c {
		r = mo.Ok(1)
	}
	return // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: a function literal that stores into the variable stops the
// following.
func Captured() mo.Result[int] {
	var r mo.Result[int]
	func() { r = mo.Ok(1) }()
	return r
}

// A return with operands is judged on the value it stores, whatever
// captures the result.
func DeferCaptured() (r mo.Result[int]) {
	defer func() {
		if r.IsOk() {
			r = mo.Err[int](errX)
		}
	}()
	return mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: a bare return follows the stores reaching it, and a
// deferred literal that stores into the result stops that.
func DeferStoringBare() (r mo.Result[int]) {
	defer func() { r = mo.Ok(1) }()
	return
}

// The initializing store and the address: these three are judged by the
// same rule. The store that initializes a local is never a use itself; the
// loads of the local are judged instead. A load is followed unless the
// address is used by something other than a load or a store.

// Not reported: &r is passed to a call, so the load of r is not followed.
func AddressEscapes() mo.Result[int] {
	var r mo.Result[int]
	decode(&r)
	return r
}

// Not reported: the same with an initializing store. That store is not a
// use, and the load is not followed because &r is passed to a call.
func AddressEscapesInitialized() mo.Result[int] {
	r := mo.Result[int]{}
	decode(&r)
	return r
}

// &r is taken, so r is not lifted, but its address is used only by a store
// and a load. The load is followed to the initializing store, which brings
// the zero. The initializing store is not reported; the return is.
func AddressLoadedOnly() mo.Result[int] {
	r := mo.Result[int]{}
	p := &r
	return *p // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// ===== Stores after the address escapes =====

// Once &r is out, any code may write r. A zero stored after that is
// reported when a load of r reads it with nothing on the way that may run
// other code.

type ptrHolder struct{ p *mo.Result[int] }

var holder ptrHolder

func sink(*mo.Result[int]) {}
func fill()                {}

func EscapedThenZero() mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	return r
}

// Arithmetic on the way does not run other code.
func EscapedThenZeroArithmetic() mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	x := 1
	_ = x
	return r
}

// Neither do a field read of another value, a builtin such as len, nor a
// branch. The read may be a copy or an argument.
func EscapedThenZeroBranch(t T, xs []int) {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	n := len(xs)
	if t.N > n {
		n++
	}
	c := r
	consume(c)
}

// One path that reaches the read with no call is enough.
func EscapedThenZeroOnePath(c bool) mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	if c {
		fill()
	}
	return r
}

// The escape on one path before the store is enough.
func EscapedOnOnePath(c bool) mo.Result[int] {
	var r mo.Result[int]
	if c {
		sink(&r)
	}
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	return r
}

// Not reported: the store initializes r before &r escapes.
func EscapedInitThenDecode(data []byte) mo.Result[int] {
	r := mo.Result[int]{}
	_ = json.Unmarshal(data, &r)
	return r
}

// Not reported: the decoder may fill r again in each round.
func EscapedResetInLoop(ds [][]byte) {
	var r mo.Result[int]
	for _, d := range ds {
		r = mo.Result[int]{}
		_ = json.Unmarshal(d, &r)
		consume(r)
	}
}

// Not reported: fill does not take &r, but the pointer held in holder lets
// it write r.
func EscapedHeldThenCall() mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	fill()
	return r
}

// Not reported: the store comes before &r escapes, and sink may write r.
func ZeroThenEscape() mo.Result[int] {
	var r mo.Result[int]
	r = mo.Result[int]{}
	sink(&r)
	return r
}

// Not reported: the store comes before &r escapes, even with nothing that
// runs code on the way to the read.
func ZeroThenHold() mo.Result[int] {
	var r mo.Result[int]
	r = mo.Result[int]{}
	holder.p = &r
	return r
}

// Not reported: r is declared in the loop, so each round has a variable of
// its own. The store comes before the escape of its round's &r. Issue #62.
func ZeroThenHoldInLoop() {
	for cond() {
		var r mo.Result[int]
		r = mo.Result[int]{}
		holder.p = &r
		consume(r)
	}
}

// Reported: here the escape of the round's own &r comes before the store.
func HoldThenZeroInLoop() {
	for cond() {
		var r mo.Result[int]
		holder.p = &r
		r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
		consume(r)
	}
}

// Not reported: close lets a goroutine waiting on ch run, and it may write
// r.
func EscapedThenClose(ch chan int) mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	close(ch)
	return r
}

// Not reported: a deferred literal may write r after the return reads it.
func EscapedDeferRewrites() (r mo.Result[int]) {
	defer func() {
		if r.IsOk() {
			r = mo.Err[int](errX)
		}
	}()
	r = mo.Result[int]{}
	return r
}

// Not reported: the same with a bare return.
func EscapedDeferRewritesBare() (r mo.Result[int]) {
	defer func() { r = mo.Err[int](errX) }()
	r = mo.Result[int]{}
	return
}

// Not reported: a go statement on the way may run code that writes r.
func EscapedThenGo() mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{}
	go fill()
	return r
}

// Not reported: a defer statement on the way, and the deferred calls run
// before the result is read.
func EscapedThenDefer() (r mo.Result[int]) {
	holder.p = &r
	r = mo.Result[int]{}
	defer fill()
	return
}

// Not reported: a receive on the way lets another goroutine write r first.
func EscapedThenReceive(ch chan int) mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	<-ch
	return r
}

// Not reported: a send on the way.
func EscapedThenSend(ch chan int) mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	ch <- 1
	return r
}

// Not reported: a select on the way.
func EscapedThenSelect(ch chan int) mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	select {
	case <-ch:
	default:
	}
	return r
}

// Not reported: a store through a pointer that may be &r.
func EscapedThenStoreThrough() mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	*holder.p = mo.Ok(1)
	return r
}

// Not reported: another store into r kills the zero.
func EscapedThenOverwrite() mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{}
	r = mo.Ok(1)
	return r
}

// Two zeros: only the second one reaches the read.
func EscapedThenZeroTwice() mo.Result[int] {
	var r mo.Result[int]
	sink(&r)
	r = mo.Result[int]{}
	r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	return r
}

// A known miss: a read through another pointer is not a direct read.
func EscapedReadThroughPointer() mo.Result[int] {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	return *holder.p
}

// A known miss: a callee that only reads the zero is not followed.
func EscapedReadByCallee() {
	var r mo.Result[int]
	holder.p = &r
	r = mo.Result[int]{}
	readHeld()
}

func readHeld() { consume(*holder.p) }

// ===== new =====

func NewNotStored() mo.Result[int] {
	p := new(mo.Result[int])
	return *p // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the value is stored before the load.
func NewStored() mo.Result[int] {
	p := new(mo.Result[int])
	*p = mo.Ok(1)
	return *p
}

// Not reported: the pointer is passed to a call before the load, which may
// store through it.
func NewPassed() mo.Result[int] {
	p := new(mo.Result[int])
	decode(p)
	return *p
}

// ===== Uses =====

func Argument() {
	consume(mo.Result[int]{}) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func ArgumentVar() {
	var r mo.Result[int]
	consume(r) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// A conversion to an interface on the way to an argument is still an
// argument.
func ArgumentInterface() {
	use(mo.Result[int]{}) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func ArgumentDeferred() {
	defer consume(mo.Result[int]{}) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// An implicit conversion has no position of its own, so the report is where
// the converted value is used.
func ConvertedToInterface() {
	var x any = mo.Result[int]{}
	use(x) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the argument is built.
func ArgumentBuilt() {
	consume(mo.Ok(1))
}

func StoreThroughPointer(dst *mo.Result[int]) {
	*dst = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

type Holder struct{ R mo.Result[int] }

func StoreField(h *Holder) {
	h.R = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

var global mo.Result[int]

func StoreGlobal() {
	global = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func StoreSliceElem(rs []mo.Result[int]) {
	var r mo.Result[int]
	rs[0] = r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the stored value is built.
func StoreBuilt(dst *mo.Result[int]) {
	*dst = mo.Err[int](errX)
}

func MethodCall() bool {
	var r mo.Result[int]
	return r.IsOk() // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func MethodCallOnLiteral() int {
	return mo.Result[int]{}.OrElse(1) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func MethodCallGet() error {
	var r mo.Result[int]
	_, err := r.Get() // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	return err
}

func Send(ch chan<- mo.Result[int]) {
	ch <- mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

func MapUpdate(m map[string]mo.Result[int]) {
	m["k"] = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: a comparison with the zero constant on the way stops a zero,
// as a nil check does.
func ComparedAndReplaced(c bool) mo.Result[int] {
	var r mo.Result[int]
	if c {
		r = mo.Ok(1)
	}
	if r == (mo.Result[int]{}) {
		r = mo.Err[int](errX)
	}
	return r
}

// The branch where the comparison says zero gives a zero.
func ComparedZero(r mo.Result[int]) mo.Result[int] {
	if r == (mo.Result[int]{}) {
		return r // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	}
	return r
}

// ===== Not uses =====

// Not reported: a comparison is not a use.
func Compare(r mo.Result[int]) bool {
	return r == mo.Result[int]{}
}

// Not reported: a comparison with a zero variable is not a use.
func CompareVar(r mo.Result[int]) bool {
	var zero mo.Result[int]
	return r != zero
}

// Not reported: an assignment to the blank identifier is not a use.
func Blank() {
	_ = mo.Result[int]{}
}

// ===== Not followed =====

// Not reported: a parameter is not a zero Result.
func Param(r mo.Result[int]) mo.Result[int] {
	return r
}

// Not reported: a call's result is not followed.
func Call() mo.Result[int] {
	return compute()
}

// Not reported: a zero Result held in a field is not followed.
func FieldLoad(h Holder) mo.Result[int] {
	return h.R
}

// Not reported: a field left out of a composite literal is not followed.
func InStruct() Holder {
	return Holder{}
}

// A zero Result written into a field of a composite literal is a store.
func InStructField() Holder {
	return Holder{R: mo.Result[int]{}} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// A zero Result written into an element of a composite literal is a store.
func InSliceElement() []mo.Result[int] {
	return []mo.Result[int]{{}} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// Not reported: the elements are built.
func InSliceBuilt() []mo.Result[int] {
	return []mo.Result[int]{mo.Ok(1)}
}

// ===== Generics and aliases =====

func Generic[E any]() mo.Result[E] {
	return mo.Result[E]{} // want `^a zero mo\.Result\[E\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

type IntResult = mo.Result[int]

func Alias() IntResult {
	return IntResult{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// ===== Function literals =====

// result-zero has no exemption for a function literal.
func InLiteral() func() mo.Result[int] {
	return func() mo.Result[int] {
		return mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	}
}

// ===== range-over-func =====

func RangeFunc(seq func(func(int) bool)) mo.Result[int] {
	for x := range seq {
		if x > 0 {
			return mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
		}
	}
	return mo.Ok(0)
}

// ===== Other types of mo =====

// Not reported: only mo.Result has a zero value that means Ok.
func ZeroIO() mo.IO[int] {
	return mo.IO[int]{}
}

// Not reported: the body sets one result only on some iterations, and the
// function returns after the loop.
func RangeSomeResults(seq func(func(int) bool)) (p *T, r mo.Result[int]) {
	r = mo.Ok(0)
	for x := range seq {
		if x > 0 {
			r = mo.Ok(x)
		}
		p = &T{}
	}
	return
}

// ===== Stores from function literals =====

// A function literal that stores a zero into a captured variable makes a
// use: the loads of the variable are no longer followed.
func StoredByLiteral() mo.Result[int] {
	r := mo.Ok(1)
	func() {
		r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	}()
	return r
}

// The same from the body of a range-over-func loop.
func StoredByRangeBody(seq func(func(int) bool)) mo.Result[int] {
	r := mo.Ok(1)
	for x := range seq {
		if x > 0 {
			r = mo.Result[int]{} // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
		}
	}
	return r
}

// An implicit conversion that flows through a φ is reported where the
// converted value is used.
func ConvertedThroughPhi(c bool) {
	var x any
	if c {
		x = mo.Result[int]{}
	} else {
		x = 1
	}
	use(x) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
}

// An explicit conversion is reported where it is written.
func ConvertedExplicitly() {
	x := any(mo.Result[int]{}) // want `^a zero mo\.Result\[int\] is Ok with a zero value; build it with mo\.Ok or mo\.Err \[result-zero\]$`
	use(x)
}

func keep(*mo.Result[int]) {}

// Not reported: a loop with no condition. go/ssa puts the φ of prev in the
// block that declares r, before r is made. The φ takes &r of the round
// before, which is another variable. Issue #62.
func Bare() {
	var prev *mo.Result[int]
	for {
		var r mo.Result[int]
		r = mo.Result[int]{}
		consume(r)
		keep(prev)
		prev = &r
		if !cond() {
			return
		}
	}
}

// The same with a goto that jumps back over the declaration.
func GotoLoop() {
	var prev *mo.Result[int]
L:
	var r mo.Result[int]
	r = mo.Result[int]{}
	consume(r)
	keep(prev)
	prev = &r
	if cond() {
		goto L
	}
}

// The same with the store in a block of its own: the walk from the φ's
// block to the store passes the allocation.
func BareStoreInBranch() {
	var prev *mo.Result[int]
	for {
		var r mo.Result[int]
		if cond() {
			r = mo.Result[int]{}
		}
		consume(r)
		keep(prev)
		prev = &r
		if !cond() {
			return
		}
	}
}
