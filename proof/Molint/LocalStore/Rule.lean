import Molint.LocalStore.Model

/-!
# The rule: the stores that reach a load

A port of `Tracer.Is` and `Tracer.load` for a load of a variable that SSA
does not lift (internal/flow/tracer.go:55, :130), with `storesReaching` and
what it calls (internal/flow/store.go:25-111), and `Tracer.followed`
(internal/flow/tracer.go:158).

`Is` on a load asks `Tracer.followed` first: a variable whose address is used
by anything but its own loads and stores, apart from function literals that
only load it, is not followed, and its load is not a nil value. For a followed
variable, `load` judges the value of each store that reaches the load, at the
store's own block: a check at the store stops the value or makes it nil, the
nil constant is nil, anything else is not (`Is` on a value that is not a φ,
a conversion, or a load).

`storesReaching` walks back from the load. In each block it finds the last
store before the point it entered at, and stops there. A block with no store
sends the walk to its predecessors, once each. The `Alloc` is a store of the
zero value.

The model has no φ, no conversion and no load as an operand (`Model.lean`),
so `Is` on a stored operand is the three-way match of `Op.isBad`.

The Go code keeps `Tracer.follow`, the memo of `followed`, and `decided`, the
memo of `phi`. They only avoid judging twice, and are left out. The
differential test holds the Go code, memo included, to this port, with one
tracer shared across the returns of a function as `checkReturnNil` does.

`fuel` bounds the walk's depth in place of the termination argument. A block
is entered at most once, so `Prog.n + 1` is enough
(`Prog.storesWalk_complete` uses it).
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-- `storeInto` (internal/flow/store.go:94): the event is a store into the
variable, or its `Alloc`. -/
def Event.stores : Event → Bool
  | .alloc => true
  | .store _ _ => true
  | .hold _ => false

/-- `storeScan` with no stop (internal/flow/store.go:77): the index of the last
store before event `end_` of block `b`, going back from `end_`. -/
def Prog.lastStore (prog : Prog) (b : Nat) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
    match prog.eventAt b i with
    | some e => if e.stores then some i else prog.lastStore b i
    | none => prog.lastStore b i

/-- The walk of `storesUntil` (internal/flow/store.go:42), with no stop: the
stores into the variable that reach event `end_` of block `b`. A path is cut at
its last store. `seen` holds the blocks that were entered after the first, and
`out` the stores found, in the order the walk finds them. -/
def Prog.storesWalk (prog : Prog) :
    Nat → Nat → Nat → List Nat → List Pos → List Nat × List Pos
  | 0, _, _, seen, out => (seen, out)
  | f + 1, b, end_, seen, out =>
    match prog.lastStore b end_ with
    | some i => (seen, out ++ [⟨b, i⟩])
    | none =>
      (prog.preds b).foldl (fun (acc : List Nat × List Pos) p =>
        if p ∈ acc.1 then acc
        else prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2) (seen, out)

/-- `storesReaching` (internal/flow/store.go:25): the stores that reach the
load. -/
def Prog.storesReaching (prog : Prog) : List Pos :=
  (prog.storesWalk (prog.n + 1) prog.ret prog.pos [] []).2

/-- `Tracer.Is` on a stored operand, at the store's site
(internal/flow/tracer.go:55): a check that the operand is nil says it is,
whatever it is. A check that it is not nil says it is not. With no check, only
the nil constant is. -/
def Op.isBad (op : Op) : Check → Bool
  | .notNil => false
  | .isNil => true
  | .absent => op == .nilC

/-- A store that brings a nil value: the `Alloc`, whose zero is the nil
constant, or a store whose operand `Is` calls nil. -/
def Prog.badAt (prog : Prog) (d : Pos) : Bool :=
  match prog.eventAt d.blk d.idx with
  | some .alloc => true
  | some (.store op chk) => op.isBad chk
  | _ => false

/-- `Tracer.load` (internal/flow/tracer.go:130): some store that reaches the
load brings a nil value. -/
def Prog.loadIsNil (prog : Prog) : Bool := prog.storesReaching.any prog.badAt

/-- What `return-nil` says of the load: `Is` on a load of a followed variable
is `Tracer.load`, and on any other variable it is false. -/
def Prog.reports (prog : Prog) : Bool := prog.followed && prog.loadIsNil

end Molint.LocalStore
