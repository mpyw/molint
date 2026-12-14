import Lean.Data.Json
import Molint.ResultZeroEscape.Runs

/-!
# What `proof/Main.lean` answers for `"fn": "resultzeroescaperuns"`
-/

namespace Molint.ResultZeroEscape

open Lean (Json toJson)

def slotJson (s : Slot) : Json := toJson [s.1, s.2]

/-- `resultzeroescaperuns`: for each read, the states of `r` that some run
within `budget` choices sees there, and whether the search was cut by `fuel`
(`Prog.runs_iff`). `cost[b][i]` is how many choices the instruction at slot
`(b, i)` makes. -/
def runsAnswer (prog : Prog) (cost : List (List Nat)) (budget fuel : Nat) : Json :=
  let (found, cut) := prog.runs cost budget fuel
  Json.mkObj [("cut", toJson cut), ("reads", toJson (found.map fun (rd, z, src, so, q) =>
    Json.mkObj [("slot", slotJson rd), ("zero", toJson z),
      ("src", match src with | some s => slotJson s | none => Json.null),
      ("srcOut", toJson so), ("quiet", toJson q)]))]

end Molint.ResultZeroEscape
