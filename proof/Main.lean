import Lean.Data.Json
import Molint.Pairing.Rule
import Molint.Pairing.Runs
import Molint.LocalStore.Json
import Molint.ReturnStore.Run
import Molint.ReturnStore.Runs
import Molint.NilValue.Json
import Molint.Memory.Json
import Molint.ResultZeroEscape.Rule
import Molint.ResultZeroEscape.Json

/-!
The model as a program, for the differential tests in the Go packages.
Each line on stdin is a JSON object naming a function and its arguments.
Each line on stdout is that function's result, as JSON.
-/

open Lean (Json toJson)
open Molint.Pairing

def checkOf : String → Except String Check
  | "none" => .ok .absent
  | "isNil" => .ok .isNil
  | "notNil" => .ok .notNil
  | other => .error s!"unknown check {other}"

/-- A pointer value: `"nil"`, `"lit"`, `"out"`, or `{"phi": block}`. -/
def prefOf (j : Json) : Except String PRef :=
  match j.getStr? with
  | .ok "nil" => .ok .nilC
  | .ok "lit" => .ok .lit
  | .ok "out" => .ok .out
  | .ok other => .error s!"unknown pointer value {other}"
  | .error _ => do return .phi (← j.getObjValAs? Nat "phi")

/-- A second result: `"bad"`, `"good"`, `"out"`, or `{"phi": block}`. -/
def srefOf (j : Json) : Except String SRef :=
  match j.getStr? with
  | .ok "bad" => .ok .bad
  | .ok "good" => .ok .good
  | .ok "out" => .ok .out
  | .ok other => .error s!"unknown second value {other}"
  | .error _ => do return .phi (← j.getObjValAs? Nat "phi")

def edgeOf (j : Json) : Except String Edge := do
  return { pred := ← j.getObjValAs? Nat "pred"
           uop := ← prefOf (← j.getObjVal? "uop")
           ucheck := ← checkOf (← j.getObjValAs? String "ucheck")
           sop := ← srefOf (← j.getObjVal? "sop") }

def blockOfJson (j : Json) : Except String Block := do
  return { hasU := ← j.getObjValAs? Bool "u"
           hasS := ← j.getObjValAs? Bool "s"
           edges := ← (← j.getObjValAs? (List Json) "edges").mapM edgeOf }

def progOf (j : Json) : Except String Prog := do
  return { blocks := ← (← j.getObjValAs? (List Json) "blocks").mapM blockOfJson
           ret := ← j.getObjValAs? Nat "ret"
           retP := ← prefOf (← j.getObjVal? "retP")
           retCheck := ← checkOf (← j.getObjValAs? String "retCheck")
           retS := ← srefOf (← j.getObjVal? "retS") }

/-- `pairing`: whether the program passes `Prog.wf`, and whether the rule
reports its return. The rule is run on a program that fails the check too:
the theorems say nothing of it, but the port must still be Go's. -/
def pairing (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let wf := prog.wf
  return Json.mkObj [("wf", toJson wf), ("reports", toJson prog.reports)]

/-- `pairingruns`: the pairs of values that the runs of the program within
`budget` calls give at its return, and whether the search ran out of `fuel`.
`cost` is how many calls each block makes. -/
def pairingRuns (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let cost ← j.getObjValAs? (List Nat) "cost"
  let budget ← j.getObjValAs? Nat "budget"
  let fuel ← j.getObjValAs? Nat "fuel"
  let (found, cut) := prog.runs cost budget fuel
  return Json.mkObj [("cut", toJson cut), ("pairs", toJson (found.map fun (p, s) => [p.name, s.name]))]

def operandOf : String → Except String Molint.ReturnStore.Operand
  | "nil" => .ok .nilC
  | "lit" => .ok .lit
  | "out" => .ok .out
  | other => .error s!"unknown stored operand {other}"

def effectOf : String → Except String Molint.ReturnStore.Effect
  | "keeps" => .ok .keeps
  | "setsNil" => .ok .setsNil
  | "setsLit" => .ok .setsLit
  | "setsOut" => .ok .setsOut
  | other => .error s!"unknown deferred effect {other}"

/-- `returnstore`: whether the rule reports `return V` in a function whose
deferred literals run in the given order, and whether some run returns the
nil constant. -/
def returnStore (j : Json) : Except String Json := do
  let stored ← operandOf (← j.getObjValAs? String "stored")
  let deferred ← (← j.getObjValAs? (List String) "deferred").mapM effectOf
  let prog : Molint.ReturnStore.Prog := { stored, deferred }
  return Json.mkObj [("reports", toJson prog.reports),
    ("returnsNil", toJson (decide (prog.Returns .nilC)))]

/-- `returnstoreruns`: every value that some run of the function loads as its
result (`Prog.mem_vals`). A function of this shape has no loop and no branch,
so the list is the whole set. -/
def returnStoreRuns (j : Json) : Except String Json := do
  let stored ← operandOf (← j.getObjValAs? String "stored")
  let deferred ← (← j.getObjValAs? (List String) "deferred").mapM effectOf
  let prog : Molint.ReturnStore.Prog := { stored, deferred }
  return Json.mkObj [("values", toJson (prog.vals.map Molint.ReturnStore.Val.name))]

namespace RZEscape

abbrev Op := Molint.ResultZeroEscape.Op
abbrev Block := Molint.ResultZeroEscape.Block
abbrev Prog := Molint.ResultZeroEscape.Prog

def opOf (j : Json) : Except String Op :=
  match j.getStr? with
  | .ok "plain" => .ok .plain
  | .ok "call" => .ok .call
  | .ok "hold" => .ok .hold
  | .ok "pass" => .ok .pass
  | .ok "storeZero" => .ok (.store true)
  | .ok "storeOther" => .ok (.store false)
  | .ok "alloc" => .ok .alloc
  | .ok "read" => .ok .read
  | .ok other => .error s!"unknown instruction {other}"
  | .error e => .error e

def blockOf (j : Json) : Except String Block := do
  return { ops := ← (← j.getObjValAs? (List Json) "ops").mapM opOf
           preds := ← j.getObjValAs? (List Nat) "preds" }

def progOf (j : Json) : Except String Prog := do
  return { blocks := ← (← j.getObjValAs? (List Json) "blocks").mapM blockOf }

/-- `resultzeroescape`: whether the program passes `Prog.wf`, and the slots
`[block, index]` of the stores that the rule reports. The rule is run on a
program that fails the check too: the theorems say nothing of it, but the
port must still be Go's. -/
def run (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  return Json.mkObj [("wf", toJson prog.wf),
    ("reported", toJson (prog.reported.map fun s => [s.1, s.2]))]

/-- `resultzeroescaperuns`: what the runs of the program within `budget`
choices see at each read, and whether the search was cut by `fuel`. -/
def runs (j : Json) : Except String Json := do
  let prog ← progOf (← j.getObjVal? "prog")
  let cost ← j.getObjValAs? (List (List Nat)) "cost"
  let budget ← j.getObjValAs? Nat "budget"
  let fuel ← j.getObjValAs? Nat "fuel"
  return Molint.ResultZeroEscape.runsAnswer prog cost budget fuel

end RZEscape

def answer (line : String) : Json :=
  let r : Except String Json := do
    let j ← Json.parse line
    match (← j.getObjValAs? String "fn") with
    | "pairing" => pairing j
    | "localstore" => Molint.LocalStore.answer j
    | "localstoreruns" => Molint.LocalStore.runsAnswer j
    | "returnstore" => returnStore j
    | "returnstoreruns" => returnStoreRuns j
    | "nilvalue" => Molint.NilValue.answer j
    | "nilvalueruns" => Molint.NilValue.runsAnswer j
    | "pairingruns" => pairingRuns j
    | "memory" => Molint.Memory.Json.memory j
    | "memoryruns" => Molint.Memory.Json.memoryRuns j
    | "resultzeroescape" => RZEscape.run j
    | "resultzeroescaperuns" => RZEscape.runs j
    | other => throw s!"unknown function {other}"
  match r with
  | .ok v => v
  | .error e => Json.mkObj [("error", toJson e)]

partial def loop (stdin stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then return
  let line := line.trimAscii.toString
  if line.isEmpty then loop stdin stdout else
  stdout.putStrLn (answer line).compress
  loop stdin stdout

def main : IO Unit := do
  loop (← IO.getStdin) (← IO.getStdout)
