import Molint.ResultZeroEscape.Run
import Molint.Oracle.Reach

/-!
# What the runs of the model read

`Run.lean` says what a run is, and `Theorems.lean` that a report is a run
that reads the stored zero with no code on the way. The oracle
(`internal/oracle_resultzero_escape_lean_test.go`) holds that run semantics to
real executions of the generated function, so it needs more than a yes: the
state `r` is in at every read, whatever it is. `Prog.runs` lists them for the
runs within a budget of calls, and `RunsTheorems.lean` proves that the list is
the set (`Prog.runs_iff`), and that the state the rule reports is among them
exactly when a run reads it (`Prog.runs_iff_returns`).

## A budget of calls

A function that loops has no last run. A run is counted by the choices it
makes: a branch that no value decides, and a call, since code that runs may
write `r` or leave it. `cost b i` is how many choices the instruction at
slot `(b, i)` makes, which the test reads from the SSA of the function (an
`If`, a call, a use of `&r` that runs code). The real oracle makes the same
choices and stops a run that makes more than `budget`, so a run the model has
and no execution has, or the other way round, is a difference of the two, not
of a bound. The charge is per slot, not per block: a read sits in the middle
of a block, and a block's cost charged on entry would drop a read that is made
before the block's last call.

## What is searched

A run is a long list of slots. What the rest of a run does depends only on the
slot it stands at, the state of `r`, and the calls made, so the search
(`Molint.Oracle.search`, `Oracle/Reach.lean`) lists these states, each once.
`Prog.runs` reads the state of `r` off the states at a read.
-/

namespace Molint.ResultZeroEscape

deriving instance Hashable for St

/-- How many choices the instruction at a slot makes. -/
def costAt (cost : List (List Nat)) (p : Slot) : Nat := (cost.getD p.1 []).getD p.2 0

/-- The choices the slots of a run make. -/
def calls (cost : List (List Nat)) (ps : List Slot) : Nat := (ps.map (costAt cost)).sum

/-- What the future of a run depends on: the slot it stands at, the state of
`r` before that instruction runs, and the choices made. -/
abbrev State := Slot × St × Nat

/-- The states an instruction leaves, whatever the holder does: one for each
way `Exec` lets it go on. -/
def Op.exec (sl : Slot) : Op → St → List St
  | .plain, s => [s]
  | .read, s => [s]
  | .hold, s => [{ s with out := true }]
  | .alloc, _ => [St.init]
  | .store z, s => [⟨s.out, z, some sl, s.out, true⟩]
  | .call, s =>
    { s with quiet := false } ::
      (if s.out then
        [true, false].map fun z => { s with zero := z, src := none, quiet := false }
      else [])
  | .pass, s =>
    { s with out := true, quiet := false } ::
      [true, false].map fun z => { s with out := true, zero := z, src := none, quiet := false }

/-- The slots that follow `p` (`Next`). -/
def Prog.nexts (prog : Prog) (p : Slot) : List Slot :=
  if p.2 < prog.len p.1 then [(p.1, p.2 + 1)]
  else if p.2 = prog.len p.1 then (prog.succs p.1).map fun c => (c, 0)
  else []

/-- The states that follow `s` within the budget: the instruction runs, and
the run goes on to a slot that follows. -/
def Prog.succ (prog : Prog) (cost : List (List Nat)) (budget : Nat) : State → List State
  | (p, s, k) =>
    if k + costAt cost p ≤ budget then
      ((prog.opAt p).exec p s).flatMap fun t =>
        (prog.nexts p).map fun q => (q, t, k + costAt cost p)
    else []

/-- The state of the empty run: at the first instruction, with `r` not there. -/
def Prog.start : State := ((0, 0), St.init, 0)

/-- What a read sees: where it is, and what `r` holds, where that came from,
whether the address was out then, and whether no code has run since. -/
abbrev Seen := Slot × Bool × Option Slot × Bool × Bool

/-- What the reads in the states found see, each once. -/
def readAll (prog : Prog) (states : List State) : List Seen :=
  (states.filterMap fun (p, s, _) =>
    if prog.opAt p = .read then some (p, s.zero, s.src, s.srcOut, s.quiet) else none).eraseDups

/-- What the runs within the budget see at the reads of the program, and
whether the search was cut by its fuel with states still to follow. A cut
search says nothing of what it did not reach, so the test fails on it. -/
def Prog.runs (prog : Prog) (cost : List (List Nat)) (budget fuel : Nat) : List Seen × Bool :=
  let r := Molint.Oracle.search Prog.start (prog.succ cost budget) fuel
  (readAll prog r.1.toList, !r.2)

end Molint.ResultZeroEscape
