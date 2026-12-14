import Lean.Data.Json
import Molint.LocalStore.Rule
import Molint.LocalStore.Runs

/-!
# What `proof/Main.lean` answers for `"fn": "localstore"`

The differential test of the loads of a variable that SSA does not lift sends a
program, as the extractor read it from the real SSA of a generated function,
and the model answers whether it passes `Prog.wf` (and which clauses fail),
whether the variable is followed, and whether the rule reports the load.

The rule is run on a program that fails the check too: the theorems say nothing
of it, but the port must still be Go's.
-/

namespace Molint.LocalStore

open Lean (Json toJson)
open Molint.Pairing (Check)

def checkOf : String → Except String Check
  | "none" => .ok .absent
  | "isNil" => .ok .isNil
  | "notNil" => .ok .notNil
  | other => .error s!"unknown check {other}"

def opOf : String → Except String Op
  | "nil" => .ok .nilC
  | "lit" => .ok .built
  | "out" => .ok .out
  | other => .error s!"unknown operand {other}"

def effectOf : String → Except String Effect
  | "keeps" => .ok .keeps
  | "setsNil" => .ok .setsNil
  | "setsLit" => .ok .setsLit
  | "setsOut" => .ok .setsOut
  | other => .error s!"unknown effect {other}"

def escapeOf : String → Except String Escape
  | "none" => .ok .noEscape
  | "loadsOnly" => .ok .loadsOnly
  | "storesInto" => .ok .storesInto
  | "addrPassed" => .ok .addrPassed
  | other => .error s!"unknown escape {other}"

def eventOf (j : Json) : Except String Event := do
  match (← j.getObjValAs? String "k") with
  | "alloc" => return .alloc
  | "store" =>
    return .store (← opOf (← j.getObjValAs? String "op")) (← checkOf (← j.getObjValAs? String "chk"))
  | "hold" => return .hold (← effectOf (← j.getObjValAs? String "eff"))
  | other => throw s!"unknown event {other}"

def blockOf (j : Json) : Except String Block := do
  return { preds := ← j.getObjValAs? (List Nat) "preds"
           events := ← (← j.getObjValAs? (List Json) "events").mapM eventOf }

def progOf (j : Json) : Except String Prog := do
  return { blocks := ← (← j.getObjValAs? (List Json) "blocks").mapM blockOf
           ret := ← j.getObjValAs? Nat "ret"
           pos := ← j.getObjValAs? Nat "pos"
           escape := ← escapeOf (← j.getObjValAs? String "escape") }

/-- `localstore`: whether the program passes `Prog.wf`, the clauses it fails,
whether the variable is followed, whether a store that reaches the load brings
a nil value, and whether the rule reports. -/
def answer (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let failed := (prog.wfParts.filter fun p => !p.2).map (·.1)
  return Json.mkObj [("wf", toJson prog.wf), ("failed", toJson failed),
    ("followed", toJson prog.followed), ("nilReaches", toJson prog.loadIsNil),
    ("reports", toJson prog.reports)]

/-- `localstoreruns`: the values that the runs of the program within `budget`
calls read at its load, and whether the search was cut by `fuel`
(`Prog.runs_iff`). `cost[b]` is how many calls block `b` makes. -/
def runsAnswer (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let cost ← j.getObjValAs? (List Nat) "cost"
  let budget ← j.getObjValAs? Nat "budget"
  let fuel ← j.getObjValAs? Nat "fuel"
  let (found, cut) := prog.runs cost budget fuel
  return Json.mkObj [("cut", toJson cut), ("values", toJson (found.map (·.name)))]

end Molint.LocalStore
