import Molint.NilValue.Rule

/-!
# What the function does: runs of the graph

The rule claims something about runs: a report means that some run reaches
the use with a bad value that the rule reports. This file says what a run is and
what it gives, without the rule's help, so that the claim is not true by
construction.

A run is a walk of the graph from the entry. It is a list of visits, the
latest first. A visit names a block and the incoming edge it was entered by.
The value of a φ-node in a run is the operand of the edge of its block's
latest visit, as an SSA program defines it: that operand is read where the
run stood before that visit.

A value is read lazily, as the value the use needs. A check is applied to
the value it is about, when that value is read:

* `v != bad` passes for a value that is not bad, and for a value from
  outside, which may be either;
* `v == bad` passes for a bad value, and for a value from outside, which
  becomes a checked bad value, the only bad value from outside that is
  reported.

So only a check on the value an edge brings narrows the run. A check on
another value is free: branches are independent, as design/rules.md says,
and that is a gap: the model cannot say that a check on one value decides
another (`correlated_unsound`).
-/

namespace Molint.NilValue

/-- A value in a run. `bad` is the bad constant, `good` a value that is
not. `badChecked` is a value from outside that passed `v == bad`. `unknown`
is a value from outside, bad or not, that no check settled. -/
inductive PV where
  | bad
  | badChecked
  | good
  | unknown
  deriving DecidableEq, Repr

/-- A bad value that the rule reports: the constant, or a value from outside
that passed a check against it. -/
def PV.reportable : PV → Bool
  | .bad => true
  | .badChecked => true
  | _ => false

/-- The check applied to a value, where the value is read. `Option.none` is
a run that the check stops. -/
def Check.apply : Check → PV → Option PV
  | .absent, v => some v
  | .notBad, .bad => Option.none
  | .notBad, .badChecked => Option.none
  | .notBad, _ => some .good
  | .isBad, .good => Option.none
  | .isBad, .unknown => some .badChecked
  | .isBad, v => some v

/-- One step of a run: block `blk`, entered by its `k`-th edge. -/
structure Visit where
  blk : Nat
  k : Nat
  deriving DecidableEq, Repr

/-- The block a run stands in. -/
def here : List Visit → Nat
  | [] => 0
  | v :: _ => v.blk

/-- `path` is a walk of the graph from the entry, latest visit first. -/
inductive Valid (prog : Prog) : List Visit → Prop where
  | nil : Valid prog []
  | cons {v : Visit} {rest : List Visit} : Valid prog rest →
      (prog.predsOf v.blk)[v.k]? = some (here rest) → Valid prog (v :: rest)

/-- The value of a reference where the run `path` stands. A φ-node the run
never visited has none. -/
def evalV (prog : Prog) : List Visit → Val → Option PV
  | _, .bad => some .bad
  | _, .built => some .good
  | _, .out => some .unknown
  | [], .phi _ => Option.none
  | v :: rest, .phi z =>
    match prog.phis[z]? with
    | some ph =>
      if v.blk = ph.blk then
        match ph.ops[v.k]? with
        | some op => (evalV prog rest op.val).bind op.check.apply
        | Option.none => Option.none
      else evalV prog rest (.phi z)
    | Option.none => Option.none

/-- What the use reads in the run `path`: the value, then the check at the
site. -/
def Prog.useValue (prog : Prog) (path : List Visit) : Option PV :=
  (evalV prog path prog.retV).bind prog.retCheck.apply

/-- `path` is a run that reaches the use with a bad value that the rule reports. -/
def Prog.Returns (prog : Prog) (path : List Visit) : Prop :=
  Valid prog path ∧ here path = prog.ret ∧
  ∃ w, prog.useValue path = some w ∧ w.reportable = true

end Molint.NilValue
