import Molint.Pairing.Rule

/-!
# What the function does: runs of the graph

The rule claims something about runs: a report means that some run returns
a nil pointer with a bad second result. This file says what a run is and
what it returns, without the rule's help, so that the claim is not true by
construction.

A run is a walk of the graph from the entry. It is a list of visits, the
latest first. A visit names a block and the incoming edge it was entered by.
The value of a φ-node in a run is the operand of the edge of its block's
latest visit, as an SSA program defines it: that operand is read where the
run stood before that visit.

A value of the pointer is read lazily, as the value the return needs. A
check is applied to the value it is about, when that value is read:

* `u != nil` passes for a value that is not nil, and for a value from
  outside, which may be either;
* `u == nil` passes for a nil value, and for a value from outside, which
  becomes a nil checked value, the only nil from outside that is reported.

So only a check on the value the return gives narrows the run. A check on
another value is free: branches are independent, as design/rules.md says,
and that is a gap: the model cannot say that a check on one value decides another (not proved, https://github.com/mpyw/molint/issues/53).
-/

namespace Molint.Pairing

/-- A pointer value in a run. `nilChecked` is a value from outside that
passed `u == nil`. `unknown` is a value from outside, nil or not, that no
check settled. -/
inductive PV where
  | nilC
  | nilChecked
  | nonNil
  | unknown
  deriving DecidableEq, Repr

/-- A nil pointer that the rule reports: the constant, or a value from
outside that passed a nil check. -/
def PV.reportable : PV → Bool
  | .nilC => true
  | .nilChecked => true
  | _ => false

/-- A value of the second result in a run. -/
inductive SV where
  | bad
  | good
  | unknown
  deriving DecidableEq, Repr

/-- The check applied to a value, where the value is read. `Option.none` is
a run that the check stops. -/
def Check.apply : Check → PV → Option PV
  | .absent, v => some v
  | .notNil, .nilC => Option.none
  | .notNil, .nilChecked => Option.none
  | .notNil, _ => some .nonNil
  | .isNil, .nonNil => Option.none
  | .isNil, .unknown => some .nilChecked
  | .isNil, v => some v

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
      (∃ e, (prog.edges v.blk)[v.k]? = some e ∧ e.pred = here rest) →
      Valid prog (v :: rest)

/-- The value of a pointer reference where the run `path` stands. A φ-node
the run never visited has none. -/
def evalP (prog : Prog) : List Visit → PRef → Option PV
  | _, .nilC => some .nilC
  | _, .lit => some .nonNil
  | _, .out => some .unknown
  | [], .phi _ => Option.none
  | v :: rest, .phi z =>
    if v.blk = z then
      match (prog.edges z)[v.k]? with
      | some e => (evalP prog rest e.uop).bind e.ucheck.apply
      | Option.none => Option.none
    else evalP prog rest (.phi z)

/-- The value of a second-result reference. -/
def evalS (prog : Prog) : List Visit → SRef → Option SV
  | _, .bad => some .bad
  | _, .good => some .good
  | _, .out => some .unknown
  | [], .phi _ => Option.none
  | v :: rest, .phi z =>
    if v.blk = z then
      match (prog.edges z)[v.k]? with
      | some e => evalS prog rest e.sop
      | Option.none => Option.none
    else evalS prog rest (.phi z)

/-- The value of a pair's pointer: the reference, then the check read at
its site, then the nil check that `flag` remembers. -/
def Alt.eval (prog : Prog) (path : List Visit) (a : Alt) : Option PV :=
  ((evalP prog path a.ref).bind a.check.apply).bind fun v =>
    if a.flag then Check.isNil.apply v else some v

/-- `path` is a run that returns a nil pointer that the rule reports, with
the bad constant as the second result. -/
def Prog.Returns (prog : Prog) (path : List Visit) : Prop :=
  Valid prog path ∧ here path = prog.ret ∧
  (∃ v, Alt.eval prog path { ref := prog.retP, check := prog.retCheck, flag := false } = some v
    ∧ v.reportable = true) ∧
  evalS prog path prog.retS = some .bad

end Molint.Pairing
