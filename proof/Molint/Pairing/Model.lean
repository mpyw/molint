/-!
# The program model of the pairing rule

`return-nil` holds a nil pointer result to the result beside it, an `error`
or a `bool`, along each edge into the φ-node block that the two share. This
file is the data that rule reads: a control-flow graph in SSA form, with the
φ-nodes of the pointer `u` and of the second result `s`, and the nil checks
that sit on the edges. See "return-nil" in design/rules.md and
`internal/flow/pair.go`.

## What is a hypothesis

go/ssa builds the graph, and the lift of the variables into φ-nodes. This
project does not prove that builder (roadmap #53, out of scope). What the
model says about its output is a hypothesis, stated here, and the
differential test (`internal/flow/pair_lean_test.go`) reads each generated
function's real SSA into this model, so the shape is held to the real SSA on
every generated program:

* a block has at most one φ-node for `u` and one for `s`;
* a φ operand is the nil constant, `&T{}`, a value from outside, or another
  φ-node of the same result;
* a nil check is on an edge into a block that has a φ-node for `u`, about
  the operand that edge brings, or at the return, about the returned `u`.
  Any other nil check of `u` is outside the model, and the test skips a
  program that has one;
* the second result has no nil check. For a trailing `bool` the analyzer
  counts none, and for a trailing `error` the test skips a program that
  checks it.

`Prog.wf` below is the decidable check that every generated program must
pass before a theorem applies to it.
-/

namespace Molint.Pairing

/-- What the branch that decides an edge says about `u`: nothing, that
`u == nil` held, or that `u != nil` held. -/
inductive Check where
  | absent
  | isNil
  | notNil
  deriving DecidableEq, Repr

/-- A value of the pointer result. `out` is a call's result or a parameter,
which the rule does not follow. `phi b` is the φ-node of `u` in block `b`. -/
inductive PRef where
  | nilC
  | lit
  | out
  | phi (blk : Nat)
  deriving DecidableEq, Repr

/-- A value of the second result: `bad` is the nil error or the constant
`true`, `good` is an error made from a concrete value or the constant
`false`, `out` is a value from outside. -/
inductive SRef where
  | bad
  | good
  | out
  | phi (blk : Nat)
  deriving DecidableEq, Repr

/-- An incoming edge of a block, from block `pred`. When the block has a
φ-node for `u`, `uop` is the operand it takes on this edge and `ucheck`
what the branch says about that operand. When it has one for `s`, `sop` is
the operand. Otherwise the field is not read. -/
structure Edge where
  pred : Nat
  uop : PRef
  ucheck : Check
  sop : SRef
  deriving DecidableEq, Repr

structure Block where
  /-- A φ-node for `u` is in this block. -/
  hasU : Bool
  /-- A φ-node for `s` is in this block. -/
  hasS : Bool
  edges : List Edge
  deriving Repr

/-- A function and one of its returns. Block 0 is the entry. `ret` is the
block of the return, `retP` and `retS` are the values it returns, and
`retCheck` is what the branches that dominate the return say about `retP`. -/
structure Prog where
  blocks : List Block
  ret : Nat
  retP : PRef
  retCheck : Check
  retS : SRef
  deriving Repr

def Prog.n (prog : Prog) : Nat := prog.blocks.length

def Prog.edges (prog : Prog) (b : Nat) : List Edge :=
  match prog.blocks[b]? with
  | some blk => blk.edges
  | none => []

def Prog.hasU (prog : Prog) (b : Nat) : Bool :=
  match prog.blocks[b]? with
  | some blk => blk.hasU
  | none => false

def Prog.hasS (prog : Prog) (b : Nat) : Bool :=
  match prog.blocks[b]? with
  | some blk => blk.hasS
  | none => false

/-- Edge `a → b` exists. -/
def Prog.Step (prog : Prog) (a b : Nat) : Prop :=
  ∃ e ∈ prog.edges b, e.pred = a

/-- `b` can be reached from `a`, by any number of edges. -/
inductive Prog.Reach (prog : Prog) : Nat → Nat → Prop where
  | refl (a : Nat) : Prog.Reach prog a a
  | tail {a b c : Nat} : Prog.Reach prog a b → prog.Step b c → Prog.Reach prog a c

/-- One round of a breadth-first search: the blocks with an edge from a
block already found. -/
def Prog.grow (prog : Prog) (seen : List Nat) : List Nat :=
  seen ++ (List.range prog.n).filter fun c =>
    decide (c ∉ seen) && (prog.edges c).any fun e => seen.contains e.pred

/-- The blocks found from `a` in `fuel` rounds. -/
def Prog.reachFrom (prog : Prog) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | f + 1 => prog.grow (prog.reachFrom a f)

/-- One round of a breadth-first search that never enters `avoid`. -/
def Prog.growAvoid (prog : Prog) (avoid : Nat) (seen : List Nat) : List Nat :=
  seen ++ (List.range prog.n).filter fun c =>
    decide (c ∉ seen) && decide (c ≠ avoid) && (prog.edges c).any fun e => seen.contains e.pred

/-- The blocks found from the entry in `fuel` rounds, never `avoid`. -/
def Prog.reachAvoid (prog : Prog) (avoid : Nat) : Nat → List Nat
  | 0 => if avoid = 0 then [] else [0]
  | f + 1 => prog.growAvoid avoid (prog.reachAvoid avoid f)

/-- `Dominates` of go/ssa: every path from the entry to `b` passes `a`. -/
def Prog.dominates (prog : Prog) (a b : Nat) : Bool :=
  a == b || !((prog.reachAvoid a prog.n).contains b)

/-- A φ operand of `u` brought along an edge from `q`: a φ-node must exist,
and its block must reach `q`, so that some run visits it before. -/
def PRef.placed (prog : Prog) (q : Nat) : PRef → Bool
  | .phi z => prog.hasU z && (prog.reachFrom z prog.n).contains q
  | _ => true

def SRef.placed (prog : Prog) (q : Nat) : SRef → Bool
  | .phi z => prog.hasS z && (prog.reachFrom z prog.n).contains q
  | _ => true

/-- Two results that are both φ-nodes are φ-nodes of one block. The rule
steps both along one edge of one block. For φ-nodes of different blocks it
takes the block of the later one, and the proofs do not cover that:
`incoherent_incomplete` is a run it misses, and `firstBlock_unsound` the
report with no run that the rule made before issue #65. -/
def PRef.coh : PRef → SRef → Bool
  | .phi a, .phi b => a == b
  | _, _ => true

/-- A check that `u == nil` held on a value that is never nil cannot pass.
The rule does not read that (the gap `dead_check_unsound` shows). -/
def PRef.deadFree : PRef → Check → Bool
  | .lit, .isNil => false
  | _, _ => true

def Block.wf (prog : Prog) (blk : Block) : Bool :=
  blk.edges.all fun e =>
    decide (e.pred < prog.n)
    && (!blk.hasU || (e.uop.placed prog e.pred && e.uop.deadFree e.ucheck))
    && (!blk.hasS || e.sop.placed prog e.pred)
    && (!(blk.hasU && blk.hasS) || e.uop.coh e.sop)

/-- The model's well-formedness check. The generator tests it on every
program, and every theorem that reads a program assumes it. -/
def Prog.wf (prog : Prog) : Bool :=
  decide (0 < prog.n)
  && decide (prog.ret < prog.n)
  && (prog.edges 0).isEmpty
  && !prog.hasU 0
  && !prog.hasS 0
  && (List.range prog.n).all (fun b => (prog.reachFrom 0 prog.n).contains b)
  && prog.blocks.all (Block.wf prog)
  && prog.retP.placed prog prog.ret
  && prog.retP.deadFree prog.retCheck
  && prog.retS.placed prog prog.ret
  && prog.retP.coh prog.retS

end Molint.Pairing
