import Molint.Pairing.Run

/-!
# The program model for variables that SSA does not lift

`Molint.Pairing` models a function whose two results are φ-nodes. A result
variable of a function with a `defer`, or a local that a function literal
captures, is not lifted into φ-nodes: go/ssa keeps it as an `Alloc`, and
every read of it is a *load*. This file extends the program of
`Molint.Pairing` with those variables. A later slice reuses it, so it holds
no rule: the rule is `Rule.lean`.

## The variables

The model has one pointer variable `u` and one second-result variable `s`
(an `error` or a `bool`). Each is in memory or lifted. A lifted variable has
no event below, only φ-nodes. A variable in memory has an `Alloc` in the
entry block, and every block lists the events on it, in order:

* `allocU`, `allocS z`: the `Alloc`, which counts as a store of the zero
  value, since SSA emits no store for a variable declared without one
  (`storeInto` in internal/flow/store.go:94). The zero of `u` is the nil
  constant. The zero of `s` is the nil error (`z = true`, bad) or `false`
  (`z = false`, good);
* `storeU op chk`, `storeS op`: a store of an operand. `chk` is what the
  branches that dominate the store say about the operand, as
  `nilcheck.At` reads it at the store's block (`SiteAt(d.block)`);
* `loadU`, `loadS`: a load, whose value is an operand `PRef.load b i` or
  `SRef.load b i` of `b`'s `i`-th event.

An instruction that is none of these is not in the list. A position is an
index into the list.

A variable is *followed* (`Prog.fu`, `Prog.fs`) when nothing but its own
loads and stores uses its address, apart from function literals that only
load it (`Tracer.followed`, internal/flow/tracer.go:163). A load of one that
is not followed is a value from outside.

## What a later slice reuses

The `Alloc` as a store of the zero, a store that carries its operand and the
check at its block, a load that is an operand, the trace of a run, and the
reading of a load as the last store before it in the trace
(`Run.lean`) are all that the former specs `local_store*` and
`return_store_deferred` (git history, 2ab8960) need beside the rule: a rule
about the stores that reach a load is a function of `Prog.storesReaching`,
and what a run does is `Prog.memU` and `Prog.memS`. Such a slice adds its
own rule file and its own counterexamples, and takes `Prog.wf` as it is or
adds clauses to `Prog.wfParts`.

## What is a hypothesis

go/ssa builds the graph, the φ-nodes, and the `Alloc`, `Store` and load
instructions. This project does not prove that builder (roadmap #53). What
the model says about its output is a hypothesis, and
`internal/pair_mem_lean_test.go` holds it to the real SSA on every
generated function. `Prog.wf` below is the decidable check that every
program must pass before a theorem applies to it. The clauses that state
something about go/ssa are listed in `Prog.wf`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- A position: the `idx`-th event of block `blk`. -/
structure Pos where
  blk : Nat
  idx : Nat
  deriving DecidableEq, Repr

/-- A value of the pointer. `phi b` is the φ-node of the pointer in block
`b`. `load b i` is the value of the load at event `i` of block `b`. -/
inductive PRef where
  | nilC
  | lit
  | out
  | phi (blk : Nat)
  | load (blk idx : Nat)
  deriving DecidableEq, Repr

/-- A value of the second result. -/
inductive SRef where
  | bad
  | good
  | out
  | phi (blk : Nat)
  | load (blk idx : Nat)
  deriving DecidableEq, Repr

/-- Which of the two variables. -/
inductive Var where
  | u
  | s
  deriving DecidableEq, Repr

/-- One event of a block. -/
inductive Event where
  | allocU
  | allocS (zeroBad : Bool)
  | storeU (op : PRef) (chk : Check)
  | storeS (op : SRef)
  | loadU
  | loadS
  deriving DecidableEq, Repr

/-- An incoming edge of a block, from block `pred`, as in `Molint.Pairing`. -/
structure Edge where
  pred : Nat
  uop : PRef
  ucheck : Check
  sop : SRef
  deriving DecidableEq, Repr

structure Block where
  hasU : Bool
  hasS : Bool
  edges : List Edge
  events : List Event
  deriving Repr

/-- A function and one of its returns. Block 0 is the entry. The return
reads `retP` and `retS` at the end of block `ret`, and `retCheck` is what
the branches that dominate the return say about `retP`. -/
structure Prog where
  blocks : List Block
  ret : Nat
  retP : PRef
  retCheck : Check
  retS : SRef
  /-- The pointer variable is followed. -/
  fu : Bool
  /-- The second-result variable is followed. -/
  fs : Bool
  deriving Repr

def Prog.n (prog : Prog) : Nat := prog.blocks.length

def Prog.edges (prog : Prog) (b : Nat) : List Edge :=
  match prog.blocks[b]? with
  | some blk => blk.edges
  | none => []

def Prog.events (prog : Prog) (b : Nat) : List Event :=
  match prog.blocks[b]? with
  | some blk => blk.events
  | none => []

def Prog.hasU (prog : Prog) (b : Nat) : Bool :=
  match prog.blocks[b]? with
  | some blk => blk.hasU
  | none => false

def Prog.hasS (prog : Prog) (b : Nat) : Bool :=
  match prog.blocks[b]? with
  | some blk => blk.hasS
  | none => false

/-- The predecessors of `b`, in the order of its edges: `b.Preds`. -/
def Prog.preds (prog : Prog) (b : Nat) : List Nat := (prog.edges b).map Edge.pred

/-- How many events there are: `len(b.Instrs)` of the model. -/
def Prog.len (prog : Prog) (b : Nat) : Nat := (prog.events b).length

/-- The total number of events, which bounds every search. -/
def Prog.size (prog : Prog) : Nat := (prog.blocks.map fun blk => blk.events.length).sum

def Prog.eventAt (prog : Prog) (p : Pos) : Option Event := (prog.events p.blk)[p.idx]?

/-- Edge `a → b` exists. -/
def Prog.Step (prog : Prog) (a b : Nat) : Prop :=
  ∃ e ∈ prog.edges b, e.pred = a

/-- `b` can be reached from `a`, by any number of edges. -/
inductive Prog.Reach (prog : Prog) : Nat → Nat → Prop where
  | refl (a : Nat) : Prog.Reach prog a a
  | tail {a b c : Nat} : Prog.Reach prog a b → prog.Step b c → Prog.Reach prog a c

/-- One round of a breadth-first search: the blocks with an edge from a
block already found, never `avoid`. -/
def Prog.grow (prog : Prog) (avoid : Option Nat) (seen : List Nat) : List Nat :=
  seen ++ (List.range prog.n).filter fun c =>
    decide (c ∉ seen) && decide (avoid ≠ some c) && (prog.edges c).any fun e => seen.contains e.pred

/-- The blocks found from `a` in `fuel` rounds, never `avoid`. -/
def Prog.reachFrom (prog : Prog) (avoid : Option Nat) (a : Nat) : Nat → List Nat
  | 0 => if avoid = some a then [] else [a]
  | f + 1 => prog.grow avoid (prog.reachFrom avoid a f)

/-- `Dominates` of go/ssa: every path from the entry to `b` passes `a`.
It holds when `a = b`, and when `b` cannot be reached from the entry
without `a`. -/
def Prog.dominates (prog : Prog) (a b : Nat) : Bool :=
  a == b || !((prog.reachFrom (some a) 0 prog.n).contains b)

/-- The zero of the variable: what the `Alloc` stores. -/
def Event.intoU : Event → Option (PRef × Check)
  | .allocU => some (.nilC, .absent)
  | .storeU op chk => some (op, chk)
  | _ => none

def Event.intoS : Event → Option SRef
  | .allocS true => some .bad
  | .allocS false => some .good
  | .storeS op => some op
  | _ => none

/-- `storeInto`: the event stores into the variable. -/
def Event.stores (v : Var) (e : Event) : Bool :=
  match v with
  | .u => e.intoU.isSome
  | .s => e.intoS.isSome

/-- The event is a load of the variable. -/
def Event.loads (v : Var) : Event → Bool
  | .loadU => v == .u
  | .loadS => v == .s
  | _ => false

def Prog.stores (prog : Prog) (v : Var) (p : Pos) : Bool :=
  match prog.eventAt p with
  | some e => e.stores v
  | none => false

/-- The pointer a store at `p` stores, and the check on it. -/
def Prog.storedU (prog : Prog) (p : Pos) : Option (PRef × Check) :=
  (prog.eventAt p).bind Event.intoU

def Prog.storedS (prog : Prog) (p : Pos) : Option SRef :=
  (prog.eventAt p).bind Event.intoS

end Molint.Memory
