import Lean.Data.Json
import Molint.Memory.Brute
import Molint.Memory.Runs
import Molint.Pairing.Runs

/-!
# The memory model as JSON

The reading of a program of `Molint.Memory` for `Main.lean`, and so for the
differential test of internal/pair_mem_lean_test.go.

A pointer value is `"nil"`, `"lit"`, `"out"`, `{"phi": block}`, or
`{"load": [block, event]}`. A second result is `"bad"`, `"good"`, `"out"`,
`{"phi": block}`, or `{"load": [block, event]}`. An event is `{"e": "allocU"}`,
`{"e": "allocS", "bad": bool}`, `{"e": "storeU", "op": value, "chk": check}`,
`{"e": "storeS", "op": value}`, `{"e": "loadU"}`, or `{"e": "loadS"}`.
-/

namespace Molint.Memory.Json

open Lean (Json toJson)
open Molint.Pairing (Check)

def checkOf : String → Except String Check
  | "none" => .ok .absent
  | "isNil" => .ok .isNil
  | "notNil" => .ok .notNil
  | other => .error s!"unknown check {other}"

def loadOf (j : Json) : Except String (Nat × Nat) := do
  match (← j.getObjVal? "load") with
  | .arr #[b, i] => return (← b.getNat?, ← i.getNat?)
  | _ => throw "a load is [block, event]"

def prefOf (j : Json) : Except String PRef :=
  match j.getStr? with
  | .ok "nil" => .ok .nilC
  | .ok "lit" => .ok .lit
  | .ok "out" => .ok .out
  | .ok other => .error s!"unknown pointer value {other}"
  | .error _ =>
    match j.getObjVal? "phi" with
    | .ok b => do return .phi (← b.getNat?)
    | .error _ => do let (b, i) ← loadOf j; return .load b i

def srefOf (j : Json) : Except String SRef :=
  match j.getStr? with
  | .ok "bad" => .ok .bad
  | .ok "good" => .ok .good
  | .ok "out" => .ok .out
  | .ok other => .error s!"unknown second value {other}"
  | .error _ =>
    match j.getObjVal? "phi" with
    | .ok b => do return .phi (← b.getNat?)
    | .error _ => do let (b, i) ← loadOf j; return .load b i

def edgeOf (j : Json) : Except String Edge := do
  return { pred := ← j.getObjValAs? Nat "pred"
           uop := ← prefOf (← j.getObjVal? "uop")
           ucheck := ← checkOf (← j.getObjValAs? String "ucheck")
           sop := ← srefOf (← j.getObjVal? "sop") }

def eventOf (j : Json) : Except String Event := do
  match (← j.getObjValAs? String "e") with
  | "allocU" => return .allocU
  | "allocS" => return .allocS (← j.getObjValAs? Bool "bad")
  | "storeU" => return .storeU (← prefOf (← j.getObjVal? "op")) (← checkOf (← j.getObjValAs? String "chk"))
  | "storeS" => return .storeS (← srefOf (← j.getObjVal? "op"))
  | "loadU" => return .loadU
  | "loadS" => return .loadS
  | other => throw s!"unknown event {other}"

def blockOf (j : Json) : Except String Block := do
  return { hasU := ← j.getObjValAs? Bool "u"
           hasS := ← j.getObjValAs? Bool "s"
           edges := ← (← j.getObjValAs? (List Json) "edges").mapM edgeOf
           events := ← (← j.getObjValAs? (List Json) "events").mapM eventOf }

def progOf (j : Json) : Except String Prog := do
  return { blocks := ← (← j.getObjValAs? (List Json) "blocks").mapM blockOf
           ret := ← j.getObjValAs? Nat "ret"
           retP := ← prefOf (← j.getObjVal? "retP")
           retCheck := ← checkOf (← j.getObjValAs? String "retCheck")
           retS := ← srefOf (← j.getObjVal? "retS")
           fu := ← j.getObjValAs? Bool "fu"
           fs := ← j.getObjValAs? Bool "fs" }

/-- `memory`: whether the program passes `Prog.wf`, whether the rule reports
its return, and, when `depth` is given, whether a run of at most that many
visits returns the pair. -/
def memory (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let parts := Json.mkObj (prog.wfParts.map fun (name, ok) => (name, toJson ok))
  let base := [("wf", toJson prog.wf), ("parts", parts), ("reports", toJson prog.reports)]
  match j.getObjValAs? Nat "depth" with
  | .ok d => return Json.mkObj (base ++ [("found", toJson (prog.search d [] ))])
  | .error _ => return Json.mkObj base

/-- `memoryruns`: the pairs of values that the runs of the program within
`budget` calls give at its return, and whether the search ran out of `fuel`.
`cost` is how many calls each block makes. -/
def memoryRuns (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let cost ← j.getObjValAs? (List Nat) "cost"
  let budget ← j.getObjValAs? Nat "budget"
  let fuel ← j.getObjValAs? Nat "fuel"
  let (found, cut) := prog.runs cost budget fuel
  return Json.mkObj [("cut", toJson cut),
    ("pairs", toJson (found.map fun (p, s) => [Molint.Pairing.PV.name p, Molint.Pairing.SV.name s]))]

end Molint.Memory.Json
