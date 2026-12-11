import Molint.LocalStore.Model

/-!
# What the function does: runs of the graph

The rule claims something about runs: a report means that some run loads a nil
value that the rule reports. This file says what a run is and what the load
reads, without the rule's help, so that the claim is not true by construction.

A run is a walk of the graph from the entry, as a list of blocks, the latest
first. It executes the events of each block in order. The variable holds a
value:

* the `Alloc` stores the nil constant;
* a store brings its operand, read through the check at the store: `u != nil`
  passes for a value that is not nil, and for a value from outside, which
  becomes a non-nil value, and `u == nil` passes for the nil constant and for
  a value from outside, which becomes a nil checked value, the only nil from
  outside that the rule reports. A check that cannot pass stops the run
  (`Check.apply` gives none);
* code that holds the address keeps the value or replaces it.

The load reads what the variable holds where it stands: after the first `pos`
events of the latest block. Nothing here reads `Rule.lean`: the last store
before the load is found by running, not by walking back.

A run is any path of the graph, so branches and loops are independent. That is
the hypothesis of design/rules.md ("The branches on the way are taken as
independent"), and the reason the rule reports `if c { p = x }; if c { return p }`
(Gaps).
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-- What code that holds the address does to the value of the variable. -/
def Effect.apply : Effect → PV → PV
  | .keeps, v => v
  | .setsNil, _ => .nilC
  | .setsLit, _ => .nonNil
  | .setsOut, _ => .unknown

/-- The value a store leaves in the variable, whatever it held before, or none
when a check stops the run. A `hold` is not a store. -/
def Event.written : Event → Option PV
  | .alloc => some .nilC
  | .store op chk => chk.apply op.val
  | .hold _ => none

/-- One event of a run: the new value of the variable, or none when a check
stops the run. -/
def Event.exec : Event → PV → Option PV
  | .alloc, _ => some .nilC
  | .store op chk, _ => chk.apply op.val
  | .hold eff, v => some (eff.apply v)

/-- The value of the variable after the first `k` events of block `b`, from
the value `v` it had when the block was entered. -/
def Prog.runTo (prog : Prog) (b : Nat) : Nat → PV → Option PV
  | 0, v => some v
  | k + 1, v =>
    (prog.runTo b k v).bind fun w =>
      match prog.eventAt b k with
      | some e => e.exec w
      | none => some w

/-- `path` is a walk of the graph from the entry, latest block first. -/
inductive Valid (prog : Prog) : List Nat → Prop where
  | start : Valid prog [0]
  | next {c b : Nat} {rest : List Nat} : Valid prog (b :: rest) → b ∈ prog.preds c →
      Valid prog (c :: b :: rest)

/-- The value of the variable after a run `path` has executed every block of
it. Before the entry nothing is stored, and the value is a dummy that no rule
reports. -/
def Prog.after (prog : Prog) : List Nat → Option PV
  | [] => some .nonNil
  | b :: rest => (prog.after rest).bind (prog.runTo b (prog.len b))

/-- What a load that stands after the first `end_` events of the latest block
of `path` reads. -/
def Prog.valueAt (prog : Prog) : List Nat → Nat → Option PV
  | [], _ => none
  | b :: rest, end_ => (prog.after rest).bind (prog.runTo b end_)

/-- `path` is a run that loads a nil value that the rule reports: the nil
constant, or a value from outside that passed a nil check. -/
def Prog.Returns (prog : Prog) (path : List Nat) : Prop :=
  Valid prog path ∧ path.head? = some prog.ret ∧
  ∃ v, prog.valueAt path prog.pos = some v ∧ v.reportable = true

end Molint.LocalStore
