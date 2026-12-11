/-!
# The rule: a return is judged on the value it stores

In a function with a `defer`, `return V` stores `V` into the result
variable, runs the deferred calls, then loads the variable. `return-nil`
reads the stored `V`, whatever a deferred literal does to the variable
afterwards (`returnStored` in internal/flow/return.go, and "return-nil" in
design/rules.md: "A `return` statement with operands is judged on the
values it stores, whatever captures the variables"). The return says nil,
and that is what the rule reads.

This file is the rule and its program, and nothing about what a run
returns. `Run.lean` says that, and `Theorems.lean` compares the two.
-/

namespace Molint.ReturnStore

/-- What the return statement stores: the nil constant, `&T{}`, or a value
from outside (a call's result or a parameter). -/
inductive Operand where
  | nilC
  | lit
  | out
  deriving DecidableEq, Repr

/-- What one deferred literal does to the result variable. It keeps it as
it was (it only loads it), or stores into it. -/
inductive Effect where
  | keeps
  | setsNil
  | setsLit
  | setsOut
  deriving DecidableEq, Repr

/-- A function with a result variable, a `return V`, and the deferred
literals in the order they run. -/
structure Prog where
  stored : Operand
  deferred : List Effect
  deriving Repr

/-- `flow.Returns`, then `Tracer.Is`: the verdict of `return-nil` on the
return. It reads the stored operand and nothing else. -/
def Prog.reports (prog : Prog) : Bool :=
  prog.stored == .nilC

end Molint.ReturnStore
