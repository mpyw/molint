import Molint.Memory.Wf

/-!
# A bounded search over runs

Not a proof. It lists the runs of at most `depth` visits and asks
`Prog.Returns` of each, with the same functions the theorems read
(`Prog.evalAlt`, `Prog.evalS`). The differential test uses it to hold the
theorems to real SSA: a program that passes `Prog.wf` and that the rule
reports must have a run, and a run the search finds must be reported. A
search that finds no run proves nothing, since a run may be longer.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The visits that extend a run. -/
def Prog.next (prog : Prog) (path : List Visit) : List Visit :=
  (List.range prog.n).flatMap fun c =>
    (List.range (prog.edges c).length).filterMap fun k =>
      if ((prog.edges c)[k]?.map Edge.pred) == some (here path) then some ⟨c, k⟩ else none

/-- `Prog.Returns`, as a `Bool`. The run is valid when it was built by
`Prog.next`. -/
def Prog.returnsB (prog : Prog) (path : List Visit) : Bool :=
  here path == prog.ret
  && (match prog.evalAlt (prog.trace path) prog.retP prog.retCheck false with
      | some v => v.reportable
      | none => false)
  && prog.evalS (prog.trace path) prog.retS == some .bad

/-- Whether some run of at most `depth` more visits returns the pair. -/
def Prog.search (prog : Prog) : Nat → List Visit → Bool
  | 0, path => prog.returnsB path
  | f + 1, path => prog.returnsB path || (prog.next path).any fun v => prog.search f (v :: path)

end Molint.Memory
