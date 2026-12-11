/-!
# The program model of `result-zero` after the address escapes

`result-zero` does not follow the loads of a variable whose address escapes:
once `&r` is out, any code may write `r`. It judges the stores instead. A
zero `Result` stored after the address escaped is reported when a direct
read of `r` sees it with nothing on the way that may run other code. See
"After the address escapes" in design/rules.md, `flow.EscapedStoresRead` in
internal/flow/escape.go, and `readAfterEscape` in internal/resultzero.go.

This file is the data that rule reads: the control-flow graph of one
function, with the instructions of one variable `r` reduced to what the rule
tells apart.

## What is a hypothesis

go/ssa builds the graph. This project does not prove that builder (roadmap
#53). What the model says about its output is a hypothesis, and the
differential test (`internal/resultzero_escape_lean_test.go`) reads each
generated function's real SSA into this model:

* an instruction is one of the seven `Op`s. `Op.stops` is the instruction
  `escapeInterrupts` stops at, and `Op.escapes` the one that `tracerFollows`
  rejects as a use of the address. The extractor reads each from the SSA,
  and a function with an instruction it does not know is skipped;
* a block lists its predecessors, and `Succs` is the same edges the other
  way round. The extractor checks that the two agree;
* a store into `r` carries whether the analyzer takes the stored value as the
  zero `Result` (`Op.store true`). A value that is not the zero constant, or a
  call's result, is outside the model (ASSUME-4 of the former spec).

`Prog.wf` is the decidable check that every theorem assumes. Its last
clause, that the allocation of `r` is the first instruction of the entry
block and the only one, is the one that costs something: for a variable
declared in a loop the Go rule reports a store that comes before the
escape. `Counter.lean` shows it.
-/

namespace Molint.ResultZeroEscape

/-- An instruction, as `flow.EscapedStoresRead` tells them apart for the
variable `r`.

* `plain`: arithmetic, a conversion, a field or element read of another
  value, a store into another variable, a map lookup or update, a branch;
* `call`: code that may run, and does not take `&r`: a call or a builtin
  other than `append`, `cap`, `complex`, `copy`, `imag`, `len`, `max`, `min`
  and `real`, a `go` or `defer` statement, the deferred calls at a return,
  a channel send or receive, a `select`, a store through a pointer of
  `r`'s type that may be `&r`, and an instruction the rule does not know;
* `hold`: a use of `&r` that runs no code: `&r` stored into another
  variable, or bound into a function literal that stores into `r`;
* `pass`: a use of `&r` that runs code, as `sink(&r)`, `go f(&r)` or
  `defer f(&r)`;
* `store z`: a store into `r`. `z` says whether the stored value is the zero
  `Result`;
* `alloc`: the allocation of `r`, which stands for the store of its zero;
* `read`: a load of `r` that is a direct read. A load that only feeds a store
  back into `r` is `plain`. -/
inductive Op where
  | plain
  | call
  | hold
  | pass
  | store (zero : Bool)
  | alloc
  | read
  deriving DecidableEq, Repr

/-- `escapeInterrupts`: the instruction may run other code, or write `r`
through another pointer (internal/flow/escape.go:94). Stores into `r` and its
allocation are not asked: the walk meets them first. -/
def Op.stops : Op → Bool
  | .call => true
  | .pass => true
  | _ => false

/-- The instruction is a use of the address that `tracerFollows` rejects
(internal/flow/tracer.go:182). -/
def Op.escapes : Op → Bool
  | .hold => true
  | .pass => true
  | _ => false

/-- The instruction lets a store before it reach a read after it: no code
runs, and `r` is not written. -/
def Op.clean : Op → Bool
  | .plain => true
  | .hold => true
  | .read => true
  | _ => false

/-- A block: its instructions, and the blocks that jump to it. -/
structure Block where
  ops : List Op
  preds : List Nat
  deriving Repr

/-- A function. Block 0 is the entry. -/
structure Prog where
  blocks : List Block
  deriving Repr

/-- A slot is an instruction of a block, as (block, index). The slot one past
the last instruction is the end of the block, where it jumps. -/
abbrev Slot := Nat × Nat

def Prog.n (prog : Prog) : Nat := prog.blocks.length

def Prog.ops (prog : Prog) (b : Nat) : List Op :=
  match prog.blocks[b]? with
  | some blk => blk.ops
  | none => []

def Prog.preds (prog : Prog) (b : Nat) : List Nat :=
  match prog.blocks[b]? with
  | some blk => blk.preds
  | none => []

def Prog.len (prog : Prog) (b : Nat) : Nat := (prog.ops b).length

/-- The instruction at a slot. The end of a block does nothing. -/
def Prog.opAt (prog : Prog) (s : Slot) : Op := (prog.ops s.1).getD s.2 .plain

/-- The blocks a block jumps to. -/
def Prog.succs (prog : Prog) (c : Nat) : List Nat :=
  (List.range prog.n).filter fun d => (prog.preds d).contains c

/-! ## A search of the graph

The walk of `storesUntil` and the reach of `escapeBefore` are both a search
that follows edges from some blocks. Go keeps a `seen` set so that each block is
entered once. The set found does not depend on it, so the port finds it by
rounds that add what one more edge reaches. `n + 1` rounds are enough, since
each round that finds something adds a block, and there are `n`. -/

/-- One round: what is in `S`, and what one edge from `S` reaches. -/
def closeStep (n : Nat) (step : Nat → List Nat) (S : List Nat) : List Nat :=
  let next := S.flatMap step
  (List.range n).filter fun y => S.contains y || next.contains y

def close (n : Nat) (step : Nat → List Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | k + 1, S => close n step k (closeStep n step S)

/-- The blocks that a path of edges from `init` reaches, `init` included. -/
def Prog.search (prog : Prog) (step : Nat → List Nat) (init : List Nat) : List Nat :=
  close prog.n step (prog.n + 1) (closeStep prog.n step init)

/-- The model's well-formedness check. The generator tests it on every
program of the shape the theorems cover, and every theorem that reads a
program assumes it.

* the entry block exists and has no predecessor;
* every predecessor is a block;
* the first instruction of the entry is the allocation of `r`, and no other
  instruction is one. Everything the theorems say starts there;
* every block can be reached from the entry. -/
def Prog.wf (prog : Prog) : Bool :=
  decide (0 < prog.n)
  && (prog.preds 0).isEmpty
  && decide (prog.opAt (0, 0) = .alloc)
  && (List.range prog.n).all (fun b =>
        (prog.preds b).all (· < prog.n)
        && (List.range (prog.len b)).all fun i =>
            decide (prog.opAt (b, i) ≠ .alloc) || (b == 0 && i == 0))
  && (List.range prog.n).all (fun b => (prog.search prog.succs [0]).contains b)

end Molint.ResultZeroEscape
