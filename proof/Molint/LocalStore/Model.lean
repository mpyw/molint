import Molint.Pairing.Run

/-!
# The program model of the loads of a variable that SSA does not lift

go/ssa keeps a local variable in memory when its address is used: a named
result of a function with a `defer`, a variable that a function literal
captures, a variable whose address is taken. Its reads are loads and its
writes are stores. `Tracer.Is` follows a load to the stores that reach it
within the function (`Tracer.load`, `storesReaching`: internal/flow/tracer.go
and internal/flow/store.go). See "Nil values" and "return-nil" in
design/rules.md. This file is the data that rule reads.

## One variable, any graph

The program has one variable `x` and one judged load of it. The graph is any
control-flow graph: blocks with their predecessors, loops, and joins. Each
block lists the events on `x`, in order:

* `alloc`: the `Alloc`. It counts as a store of the zero value, the nil
  constant, since SSA emits no store for `var p *T` or for a named result
  (`storeInto` in internal/flow/store.go:94);
* `store op chk`: a store of an operand. `chk` is what the branches that
  dominate the store say about the operand, as `nilcheck.At` reads it at the
  store's block (`SiteAt(d.block)`, internal/flow/tracer.go:131);
* `hold eff`: code that holds the address of `x` runs here: a deferred
  literal at the `RunDefers` of a return, a call that takes `&x`, or a
  literal that is called. The rule never reads it. The run does: the code
  keeps `x` as it was, or stores into it.

An instruction that is none of these is not in the list, since the rule
looks only for stores into `x`. The judged load is not in the list either: it
is the gap before the `pos`-th event of block `ret`. A bare `return` of a
function with a `defer` loads its result after the `RunDefers`, so a deferred
literal's `hold` is before the load. A `return p` of a captured local loads
`p` where the statement stands.

## What is a hypothesis

go/ssa builds the graph and the instructions. This project does not prove that
builder (roadmap #53). What the model says about its output is a hypothesis,
and `internal/localstore_lean_test.go` reads each generated function's real
SSA into this model, so the shape is held to the real SSA on every generated
program:

* a stored operand is the nil constant, an allocation (`&T{}`), or a value
  from outside (a call's result or a parameter). A φ, a conversion or a load
  is outside the model, and the test skips a function that has one. A store of
  a load of `x` itself is one of them: it is also the program on which the
  analyzer recurses without end when a loop stores it back
  (internal/flow/tracer.go:84, INVARIANTS M11), so the test leaves it out;
* `escape` is read from the referrers of the `Alloc`, not from the rule
  (`Escape`);
* branches and loops are taken as independent, as design/rules.md says: every
  path of the graph is a run. The gap when they correlate is
  `if p == nil { p = def }; return p`, where the check is on an earlier load,
  which the rule does not carry over (design/rules.md, Gaps).

`Prog.wf` is the decidable check that every generated program must pass before
a theorem applies to it. It is as small as the proofs let it be.
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-- A stored operand. `built` is `&T{}`, which is never nil. `out` is a call's
result or a parameter, which the rule does not follow. -/
inductive Op where
  | nilC
  | built
  | out
  deriving DecidableEq, Repr

/-- The value an operand has in a run: the nil constant, a value that is not
nil, or a value from outside that no check has settled. -/
def Op.val : Op → PV
  | .nilC => .nilC
  | .built => .nonNil
  | .out => .unknown

/-- What code that holds the address does to the variable when it runs: keeps
it, or stores a nil constant, a built value, or a value from outside. -/
inductive Effect where
  | keeps
  | setsNil
  | setsLit
  | setsOut
  deriving DecidableEq, Repr

/-- How the address of the variable is used, apart from its own loads and
stores. This is what `Tracer.followed` reads
(`tracerFollows`, internal/flow/tracer.go:176):

* `noEscape`: nothing else uses it;
* `loadsOnly`: a function literal captures it and only reads it, as in
  `defer func() { if err != nil { log(err) } }()`;
* `storesInto`: a function literal captures it and assigns to it;
* `addrPassed`: `&x` is passed to a call, or stored somewhere. -/
inductive Escape where
  | noEscape
  | loadsOnly
  | storesInto
  | addrPassed
  deriving DecidableEq, Repr

/-- One event on the variable. -/
inductive Event where
  | alloc
  | store (op : Op) (chk : Check)
  | hold (eff : Effect)
  deriving DecidableEq, Repr

/-- A block: the blocks it is entered from, one entry per edge as `b.Preds`
lists them, and its events in order. -/
structure Block where
  preds : List Nat
  events : List Event
  deriving Repr

/-- A function and one load of its variable. Block 0 is the entry. The load
is in block `ret`, after the first `pos` events of the block. -/
structure Prog where
  blocks : List Block
  ret : Nat
  pos : Nat
  escape : Escape
  deriving Repr

/-- The position of an event: its block, and its index in the block's list. -/
structure Pos where
  blk : Nat
  idx : Nat
  deriving DecidableEq, Repr

def Prog.n (prog : Prog) : Nat := prog.blocks.length

def Prog.preds (prog : Prog) (b : Nat) : List Nat :=
  match prog.blocks[b]? with
  | some blk => blk.preds
  | none => []

def Prog.events (prog : Prog) (b : Nat) : List Event :=
  match prog.blocks[b]? with
  | some blk => blk.events
  | none => []

/-- How many events a block has: `len(b.Instrs)` of the model. -/
def Prog.len (prog : Prog) (b : Nat) : Nat := (prog.events b).length

def Prog.eventAt (prog : Prog) (b i : Nat) : Option Event := (prog.events b)[i]?

/-- `Tracer.followed` (internal/flow/tracer.go:158): nothing but the
variable's own loads and stores uses its address, apart from function
literals that only load it. -/
def Escape.followed : Escape → Bool
  | .noEscape => true
  | .loadsOnly => true
  | .storesInto => false
  | .addrPassed => false

def Prog.followed (prog : Prog) : Bool := prog.escape.followed

/-- Edge `a → b` exists. -/
def Prog.Step (prog : Prog) (a b : Nat) : Prop := a ∈ prog.preds b

/-- `b` can be reached from `a`, by any number of edges. -/
inductive Prog.Reach (prog : Prog) : Nat → Nat → Prop where
  | refl (a : Nat) : Prog.Reach prog a a
  | tail {a b c : Nat} : Prog.Reach prog a b → prog.Step b c → Prog.Reach prog a c

/-- One round of a breadth-first search: the blocks with an edge from a block
already found. -/
def Prog.grow (prog : Prog) (seen : List Nat) : List Nat :=
  seen ++ (List.range prog.n).filter fun c =>
    decide (c ∉ seen) && (prog.preds c).any fun p => seen.contains p

/-- The blocks found from `a` in `fuel` rounds. -/
def Prog.reachFrom (prog : Prog) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | f + 1 => prog.grow (prog.reachFrom a f)

/-! ## Well-formedness -/

/-- The graph is a graph: block 0 is the entry and nothing enters it, every
edge comes from a block, every block is reached from the entry, and the load
is in a block, at a gap between its events. go/ssa deletes a block that no
edge reaches. -/
def Prog.shapeOk (prog : Prog) : Bool :=
  decide (0 < prog.n)
  && decide (prog.ret < prog.n)
  && decide (prog.pos ≤ prog.len prog.ret)
  && (prog.preds 0).isEmpty
  && (List.range prog.n).all (fun b => (prog.preds b).all fun p => decide (p < prog.n))
  && (List.range prog.n).all (fun b => (prog.reachFrom 0 prog.n).contains b)

/-- The code that holds the address of a followed variable only reads it.
A literal that stores into it, or `&x` passed to a call, makes the variable
not followed (`Escape.followed`). -/
def Prog.holdsOk (prog : Prog) : Bool :=
  !prog.followed || (prog.blocks.all fun blk => blk.events.all fun
    | .hold eff => eff == .keeps
    | _ => true)

/-- The check on a stored operand can pass: no `&T{}` is checked nil, and no
nil constant is checked non-nil. The rule reads a check on a value, and
reports a value checked nil whatever it is (`dead_check_unsound`). -/
def Prog.deadOk (prog : Prog) : Bool :=
  prog.blocks.all fun blk => blk.events.all fun
    | .store op chk => (chk.apply op.val).isSome
    | _ => true

/-- Each clause of `Prog.wf`, by name, so that the test can say which a program
fails. -/
def Prog.wfParts (prog : Prog) : List (String × Bool) :=
  [("shape", prog.shapeOk), ("holds", prog.holdsOk), ("deadCheck", prog.deadOk)]

/-- The model's well-formedness check. The generator tests it on every
program, and the theorems that read a run assume it. -/
def Prog.wf (prog : Prog) : Bool := prog.wfParts.all (·.2)

end Molint.LocalStore
