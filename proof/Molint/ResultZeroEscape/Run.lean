import Molint.ResultZeroEscape.Model

/-!
# What the function does: runs of the graph

The rule claims something about runs: a report means that a run reads the
zero that the store wrote, after the address escaped, with no code on the
way. This file says what a run is and what it observes, without the rule's
help, so that the claim is not true by construction.

A run walks the graph from the first instruction of the entry block, one slot
at a time. The state records what `r` holds and where it came from:

* `out`: the address of `r` is out. A `hold` or a `pass` sets it, and the
  allocation clears it;
* `zero`: `r` holds the zero `Result`;
* `src`: the store that wrote what `r` holds, if no other code has written
  it since;
* `srcOut`: the address was out when that store ran;
* `quiet`: no code has run since that store.

The rule never reads this record. Code that runs, a `call` or a `pass`, is
free to write `r` once the address is out, with the zero or with another
value (the holder of the former spec). It may also leave `r` as it was.
`Exec` allows each, so a theorem about every run holds whatever the holder
does.
-/

namespace Molint.ResultZeroEscape

structure St where
  out : Bool
  zero : Bool
  src : Option Slot
  srcOut : Bool
  quiet : Bool
  deriving DecidableEq, Repr

/-- Before the allocation, `r` is not there. Whatever the state is, the
allocation sets it. -/
def St.init : St := ⟨false, true, none, false, true⟩

/-- One instruction at slot `sl`, run in state `s`. -/
inductive Exec (sl : Slot) : Op → St → St → Prop where
  | plain {s : St} : Exec sl .plain s s
  | read {s : St} : Exec sl .read s s
  | hold {s : St} : Exec sl .hold s { s with out := true }
  /-- The allocation is a store of the zero, into a variable that nothing
  holds yet. -/
  | alloc {s : St} : Exec sl .alloc s St.init
  | store {s : St} (z : Bool) :
      Exec sl (.store z) s ⟨s.out, z, some sl, s.out, true⟩
  /-- Code runs and leaves `r` as it was. -/
  | callKeep {s : St} : Exec sl .call s { s with quiet := false }
  /-- Code runs and writes `r`, with either value. It can only do so once
  the address is out. -/
  | callWrite {s : St} (z : Bool) (h : s.out = true) :
      Exec sl .call s { s with zero := z, src := none, quiet := false }
  /-- A call that takes `&r` is where the address gets out, and the callee
  may write through it at once. -/
  | passKeep {s : St} : Exec sl .pass s { s with out := true, quiet := false }
  | passWrite {s : St} (z : Bool) :
      Exec sl .pass s { s with out := true, zero := z, src := none, quiet := false }

/-- `q` follows `p`: the next instruction of the block, or the first of a
block that the end of this one jumps to. -/
inductive Next (prog : Prog) : Slot → Slot → Prop where
  | inBlock {b i : Nat} : i < prog.len b → Next prog (b, i) (b, i + 1)
  | jump {b c : Nat} : b ∈ prog.preds c → Next prog (b, prog.len b) (c, 0)

/-- A walk from slot `p` to slot `q`. The list holds the slots that run, in
order, and not `q`. -/
inductive Along (prog : Prog) : Slot → List Slot → Slot → Prop where
  | nil {p : Slot} : Along prog p [] p
  | cons {p p' q : Slot} {ps : List Slot} :
      Next prog p p' → Along prog p' ps q → Along prog p (p :: ps) q

/-- The state after running the slots, from one state, and whatever the
holder does. -/
inductive Runs (prog : Prog) : List Slot → St → St → Prop where
  | nil {s : St} : Runs prog [] s s
  | cons {p : Slot} {ps : List Slot} {s s' s'' : St} :
      Exec p (prog.opAt p) s s' → Runs prog ps s' s'' → Runs prog (p :: ps) s s''

/-- What the rule is about: `r` holds the zero that the store at `st` wrote,
the address was out when it ran, and no code has run since. -/
def St.reads (s : St) (st : Slot) : Prop :=
  s.zero = true ∧ s.src = some st ∧ s.srcOut = true ∧ s.quiet = true

end Molint.ResultZeroEscape
