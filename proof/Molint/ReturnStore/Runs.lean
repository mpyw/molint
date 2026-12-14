import Molint.ReturnStore.Run

/-!
# What the runs of the return store give

`Prog.Returns` (`Run.lean`) says that some run loads a value as the result.
The oracle holds this run semantics to real executions of the generated
function, so it needs the list of every value some run can load, not one
yes. `Prog.vals` is that list, and `Prog.mem_vals` says it is `Returns`.

A function of this shape has no loop and no branch, so no budget of calls
is needed: every run is listed.
-/

namespace Molint.ReturnStore

/-- The names the JSON of the oracle gives the values. -/
def Val.name : Val → String
  | .nilC => "nilC"
  | .nilOut => "nilOut"
  | .nonNil => "nonNil"

/-- Every value that some run loads as the result. -/
def Prog.vals (prog : Prog) : List Val :=
  (prog.stored.vals.flatMap (applyAll prog.deferred)).eraseDups

/-- **The oracle's list is `Returns`**: a value is listed exactly when some
run loads it as the result. -/
theorem Prog.mem_vals {prog : Prog} {v : Val} : v ∈ prog.vals ↔ prog.Returns v := by
  simp only [Prog.vals, Prog.Returns, List.mem_eraseDups, List.mem_flatMap]

end Molint.ReturnStore
