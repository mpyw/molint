import Lean.Data.Json
import Molint.NilValue.Rule
import Molint.NilValue.Runs

/-!
# The nil value model as JSON

What `proof/Main.lean` reads for the differential test of the nil value rule
(`internal/nilvalue_lean_test.go`) and what it answers. A value is `"bad"`,
`"built"`, `"out"`, or `{"phi": id}`. A check is `"none"`, `"isBad"` or
`"notBad"`. The names are the model's, so that a reader of another bad
constant can use them as they are.
-/

namespace Molint.NilValue

open Lean (Json toJson)

def checkOfJson : String → Except String Check
  | "none" => .ok .absent
  | "isBad" => .ok .isBad
  | "notBad" => .ok .notBad
  | other => .error s!"unknown check {other}"

def valOfJson (j : Json) : Except String Val :=
  match j.getStr? with
  | .ok "bad" => .ok .bad
  | .ok "built" => .ok .built
  | .ok "out" => .ok .out
  | .ok other => .error s!"unknown pointer value {other}"
  | .error _ => do return .phi (← j.getObjValAs? Nat "phi")

def operandOfJson (j : Json) : Except String Operand := do
  return { val := ← valOfJson (← j.getObjVal? "val")
           check := ← checkOfJson (← j.getObjValAs? String "check") }

def phiOfJson (j : Json) : Except String Phi := do
  return { blk := ← j.getObjValAs? Nat "blk"
           ops := ← (← j.getObjValAs? (List Json) "ops").mapM operandOfJson }

def progOfJson (j : Json) : Except String Prog := do
  return { preds := ← j.getObjValAs? (List (List Nat)) "preds"
           phis := ← (← j.getObjValAs? (List Json) "phis").mapM phiOfJson
           ret := ← j.getObjValAs? Nat "ret"
           retV := ← valOfJson (← j.getObjVal? "retV")
           retCheck := ← checkOfJson (← j.getObjValAs? String "retCheck") }

/-- `nilvalue`: whether the program passes `Prog.wf`, and whether the rule
reports its use. The rule is run on a program that fails the check too: the
theorems say nothing of it, but the port must still be Go's. -/
def answer (j : Json) : Except String Json := do
  let prog ← progOfJson (← j.getObjVal? "prog")
  return Json.mkObj [("wf", toJson prog.wf), ("reports", toJson prog.reports)]

def pvName : PV → String
  | .bad => "bad"
  | .badChecked => "badChecked"
  | .good => "good"
  | .unknown => "unknown"

def useOfJson (j : Json) : Except String Use := do
  return { ret := ← j.getObjValAs? Nat "ret"
           v := ← valOfJson (← j.getObjVal? "v")
           check := ← checkOfJson (← j.getObjValAs? String "check") }

/-- `nilvalueruns`: for each use, the values that some run within `budget`
calls gives there, and whether the search was cut by `fuel`
(`Prog.runs_iff`). `cost[b]` is how many calls block `b` makes. -/
def runsAnswer (j : Json) : Except String Json := do
  let preds ← j.getObjValAs? (List (List Nat)) "preds"
  let phis ← (← j.getObjValAs? (List Json) "phis").mapM phiOfJson
  let uses ← (← j.getObjValAs? (List Json) "uses").mapM useOfJson
  let cost ← j.getObjValAs? (List Nat) "cost"
  let budget ← j.getObjValAs? Nat "budget"
  let fuel ← j.getObjValAs? Nat "fuel"
  let prog : Prog := { preds, phis, ret := 0, retV := .bad, retCheck := .absent }
  let (found, cut) := prog.runs cost budget uses fuel
  let values := (List.range uses.length).map fun i =>
    toJson ((found.filter (·.1 == i)).map fun (_, pv) => pvName pv)
  return Json.mkObj [("cut", toJson cut), ("values", toJson values)]

end Molint.NilValue
