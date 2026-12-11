import Molint.ReturnStore.Rule

/-!
# What the function returns

The run stores the operand into the result variable, runs the deferred
literals in order, and loads the variable. Each literal keeps what the
variable holds or replaces it. A value from outside may be nil or not,
and a run takes either.

A set of values is a list: a program can return any of them, on some run.
-/

namespace Molint.ReturnStore

/-- A value of the result variable in a run. `nilOut` is a value from
outside that happens to be nil, which the rule does not report. -/
inductive Val where
  | nilC
  | nilOut
  | nonNil
  deriving DecidableEq, Repr

/-- The values a stored operand can give. -/
def Operand.vals : Operand → List Val
  | .nilC => [.nilC]
  | .lit => [.nonNil]
  | .out => [.nilOut, .nonNil]

/-- The values the variable can hold after one deferred literal ran. -/
def Effect.apply : Effect → Val → List Val
  | .keeps, v => [v]
  | .setsNil, _ => [.nilC]
  | .setsLit, _ => [.nonNil]
  | .setsOut, _ => [.nilOut, .nonNil]

/-- What the deferred literals leave, from a value they start with. -/
def applyAll : List Effect → Val → List Val
  | [], v => [v]
  | e :: es, v => (e.apply v).flatMap (applyAll es)

/-- Some run loads `v` as the result. -/
def Prog.Returns (prog : Prog) (v : Val) : Prop :=
  ∃ w ∈ prog.stored.vals, v ∈ applyAll prog.deferred w

instance (prog : Prog) (v : Val) : Decidable (prog.Returns v) := by
  unfold Prog.Returns
  infer_instance

end Molint.ReturnStore
