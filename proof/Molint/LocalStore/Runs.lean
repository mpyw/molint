import Molint.LocalStore.Run
import Molint.Pairing.Runs
import Molint.Oracle.Runs

/-!
# What the runs of the local store model load

`Prog.Returns` (`Run.lean`) says that some run loads a nil value that the
rule reports. The oracle holds this run semantics to real executions of the
generated function, so it needs more than a yes: the value that each run
reads where the load stands, whatever it is. `Prog.runs` lists them for the
runs within a budget of calls (`Molint.Oracle.runs`).

A run of `Run.lean` is a walk that starts at block 0. The oracle's search
extends a run by one visit, so it works on the visits after the entry, latest
first (`visits`), and the run of `Run.lean` is `visits ++ [0]`.

This file holds the definitions the model answers with. The theorems that say
the list is the set are in `RunsTheorems.lean`.
-/

namespace Molint.LocalStore

open Molint.Pairing (PV)

/-- The block a run stands in: the latest visit, or the entry. -/
def stand (visits : List Nat) : Nat := visits.headD 0

/-- The calls the blocks of a run make, counting every visit. `cost b` is how
many calls block `b` makes. -/
def calls (cost : List Nat) (path : List Nat) : Nat := (path.map fun b => cost.getD b 0).sum

/-- The visits that leave block `b`: the blocks that list `b` among their
predecessors, each once. -/
def Prog.leaving (prog : Prog) (b : Nat) : List Nat :=
  (List.range prog.n).filter fun c => (prog.preds c).contains b

/-- What a run gives where the load stands: the value it reads, when the run
is in the block of the load and no check stopped it. -/
def Prog.obs (prog : Prog) (visits : List Nat) : List PV :=
  if stand visits = prog.ret then (prog.valueAt (visits ++ [0]) prog.pos).toList else []

/-- The values the runs within the budget read at the load, and whether the
search was cut by its fuel. -/
def Prog.runs (prog : Prog) (cost : List Nat) (budget fuel : Nat) : List PV × Bool :=
  Molint.Oracle.runs stand id prog.leaving cost budget prog.obs fuel

end Molint.LocalStore
