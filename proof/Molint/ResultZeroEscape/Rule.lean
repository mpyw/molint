import Molint.ResultZeroEscape.Model

/-!
# The rule: `flow.EscapedStoresRead`

A port of `EscapedStoresRead` and what `checkResultZero` does with it
(internal/flow/escape.go:22, internal/resultzero.go:34). A store into `r` is
reported when

1. it stores the zero `Result` (`check` on the stored value),
2. the address of `r` has escaped before it (`escapeBefore`), and
3. some direct read of `r` is reached from it by a path with nothing on the
   way that may run other code (`storesUntil` with the stop of
   `escapeInterrupts`).

The Go walk keeps a `seen` set of blocks. Here a block is entered once by
the search of `Model.lean`, which finds the same blocks.

This file is the rule and nothing about what a run does. `Run.lean` says
that, and `Theorems.lean` compares the two.
-/

namespace Molint.ResultZeroEscape

/-- What the walk of `storeScan` meets first, going back from a slot
(internal/flow/store.go:77). A store into `r`, or its allocation, ends the
path with a value. An instruction `escapeInterrupts` accepts ends it with
nothing. -/
inductive Scan where
  | stop
  | opened
  | store (i : Nat)
  | alloc
  deriving DecidableEq, Repr

/-- `storeScan`: go back from index `e`. A store into `r` is checked before
the stop, as in Go. -/
def scan (ops : List Op) : Nat → Scan
  | 0 => .opened
  | i + 1 =>
    match ops.getD i .plain with
    | .store _ => .store i
    | .alloc => .alloc
    | o => if o.stops then .stop else scan ops i

/-- The blocks that the walk goes on to from `q`, which it entered at the end
(`for _, p := range b.Preds` in `storesUntil`, internal/flow/store.go:42):
those before a block that neither stored nor stopped. -/
def Prog.openPreds (prog : Prog) (q : Nat) : List Nat :=
  match scan (prog.ops q) (prog.len q) with
  | .opened => prog.preds q
  | _ => []

/-- The store a block gives when it is entered at its end. -/
def Prog.found (prog : Prog) (q : Nat) : Option Slot :=
  match scan (prog.ops q) (prog.len q) with
  | .store i => some (q, i)
  | _ => none

/-- `storesUntil` from index `e` of block `c`: the stores that reach it with
nothing in between that stops the walk. The allocation counts as a store
that is not listed (`d.instr.(*ssa.Store)` in `EscapedStoresRead`). -/
def Prog.hits (prog : Prog) (c e : Nat) : List Slot :=
  match scan (prog.ops c) e with
  | .store i => [(c, i)]
  | .opened => (prog.search prog.openPreds (prog.preds c)).filterMap prog.found
  | _ => []

/-- The slots of the instructions that satisfy `p`. -/
def Prog.slotsWhere (prog : Prog) (p : Op → Bool) : List Slot :=
  (List.range prog.n).flatMap fun b =>
    (List.range (prog.len b)).filterMap fun i =>
      if p (prog.opAt (b, i)) then some (b, i) else none

/-- The direct reads: the loads of `r` that are not skipped by
`escapeSelfCopy`. The extractor marks those `plain`. -/
def Prog.reads (prog : Prog) : List Slot := prog.slotsWhere (· == .read)

/-- The stores a direct read reaches (`out` of `EscapedStoresRead`). -/
def Prog.readStores (prog : Prog) : List Slot :=
  prog.reads.flatMap fun r => prog.hits r.1 r.2

/-- The allocation of `r` is none of instructions `j` to `m - 1` of block
`b` (`allocBefore` of `escapeBefore`, with `j = 0`). -/
def Prog.noAlloc (prog : Prog) (b j m : Nat) : Bool :=
  (List.range m).all fun k => decide (k < j) || prog.opAt (b, k) != .alloc

/-- The blocks the reach of `escapeBefore` goes on to from `c`: none when `c`
makes `r` anew, since a path through the allocation reaches a new variable. -/
def Prog.clearSuccs (prog : Prog) (c : Nat) : List Nat :=
  if prog.noAlloc c 0 (prog.len c) then prog.succs c else []

/-- `escapeBefore` (internal/flow/escape.go:67): some escape is earlier in
the block of the store, or in a block from which that block is reached by
one edge or more, with no allocation of `r` between the two. A variable
declared in a loop is made anew in each round, and the escape of the round
before is the address of another variable. In go/ssa an escape uses the
allocation, so it comes after it in its block, and the first two tests of
`noAlloc` hold. The Go code leaves them out. The model keeps them, since it
places the allocation anywhere. -/
def Prog.escapeBefore (prog : Prog) (b i : Nat) : Bool :=
  (prog.slotsWhere Op.escapes).any fun e =>
    (e.1 == b && decide (e.2 < i) && prog.noAlloc b (e.2 + 1) i)
    || (prog.noAlloc e.1 (e.2 + 1) (prog.len e.1) && prog.noAlloc b 0 i
        && (prog.search prog.clearSuccs (prog.succs e.1)).contains b)

/-- What `checkResultZero` says of the store at slot `(b, i)`: it stores the
zero, a direct read reaches it, and the address escaped before it. -/
def Prog.reports (prog : Prog) (b i : Nat) : Bool :=
  prog.opAt (b, i) == .store true && prog.readStores.contains (b, i) && prog.escapeBefore b i

/-- Every store the rule reports, in block order. The stores a read reaches
are listed once, for all the stores: `Prog.mem_reported` says it is the
stores `reports` accepts. -/
def Prog.reported (prog : Prog) : List Slot :=
  let reached := prog.readStores
  (prog.slotsWhere fun o => o == .store true).filter fun s =>
    reached.contains s && prog.escapeBefore s.1 s.2

end Molint.ResultZeroEscape
