/-!
# The program model of the nil value rule

A nil value is a value that `Tracer.Is` in `internal/flow/tracer.go` calls
nil: the constant, a φ-node with an edge that brings one, a value that a
dominating branch checks to be nil. `return-nil`, `field-nil-store`,
`wrap-nil` and `unwrap-nil` rest on it. See "Nil values" in
design/rules.md. This file is the data the rule reads: a control-flow graph
in SSA form, with every pointer φ-node and the nil checks that sit on the
φ edges and at the use.

## What is a hypothesis

go/ssa builds the graph and the φ-nodes. This project does not prove that
builder (roadmap #53, out of scope). What the model says about its output
is a hypothesis, and the differential test
(`internal/nilvalue_lean_test.go`) reads each generated function's real SSA
into this model, so the shape is held to the real SSA on every generated
program:

* a φ operand is the nil constant, `&T{}`, a value from outside (a call's
  result or a parameter), or another φ-node;
* a φ-node has one operand per incoming edge of its block, in the order of
  the block's predecessors;
* the check of an operand is what `nilcheck.OnEdge` says of that operand on
  its edge, and the check at the use is what `nilcheck.At` says. The rule
  reads no other check, so unlike the pairing rule this model has no
  hypothesis about checks elsewhere;
* a conversion between pointer types is outside the model, and the test
  skips a function that has one.

`Prog.wf` below is the decidable check that every generated program must
pass before a theorem applies to it. It is as small as the soundness proof
lets it be: completeness (`Prog.reports_complete`) needs none of it.
-/

namespace Molint.NilValue

/-- What the branch that decides an edge, or a block, says about a value:
nothing, that `v == nil` held, or that `v != nil` held. -/
inductive Check where
  | absent
  | isNil
  | notNil
  deriving DecidableEq, Repr

/-- A pointer value. `out` is a call's result or a parameter, which the rule
does not follow. `lit` is `&T{}`. `phi id` is the φ-node `id` of the
program. -/
inductive Val where
  | nilC
  | lit
  | out
  | phi (id : Nat)
  deriving DecidableEq, Repr

/-- What a φ-node takes on one incoming edge: the value, and what the branch
on that edge says about it. -/
structure Operand where
  val : Val
  check : Check
  deriving DecidableEq, Repr

/-- A φ-node of block `blk`. `ops[k]` is what it takes when the block is
entered by its `k`-th incoming edge. Any number of φ-nodes may sit in one
block. -/
structure Phi where
  blk : Nat
  ops : List Operand
  deriving DecidableEq, Repr

/-- A function and one use of a pointer in it. `preds[b]` lists the
predecessors of block `b`, one entry per incoming edge, in the order the
φ-nodes read them. Block 0 is the entry. The use is in block `ret`: it
reads `retV`, and `retCheck` is what the branches that dominate the use say
about it. -/
structure Prog where
  preds : List (List Nat)
  phis : List Phi
  ret : Nat
  retV : Val
  retCheck : Check
  deriving Repr

def Prog.n (prog : Prog) : Nat := prog.preds.length

/-- The sources of the edges into `b`. -/
def Prog.predsOf (prog : Prog) (b : Nat) : List Nat := (prog.preds[b]?).getD []

/-- Edge `a → b` exists. -/
def Prog.Step (prog : Prog) (a b : Nat) : Prop := a ∈ prog.predsOf b

/-- `b` can be reached from `a`, by any number of edges. -/
inductive Prog.Reach (prog : Prog) : Nat → Nat → Prop where
  | refl (a : Nat) : Prog.Reach prog a a
  | tail {a b c : Nat} : Prog.Reach prog a b → prog.Step b c → Prog.Reach prog a c

/-- One round of a breadth-first search: the blocks with an edge from a
block already found. -/
def Prog.grow (prog : Prog) (seen : List Nat) : List Nat :=
  seen ++ (List.range prog.n).filter fun c =>
    decide (c ∉ seen) && (prog.predsOf c).any fun p => seen.contains p

/-- The blocks found from `a` in `fuel` rounds. -/
def Prog.reachFrom (prog : Prog) (a : Nat) : Nat → List Nat
  | 0 => [a]
  | f + 1 => prog.grow (prog.reachFrom a f)

/-- A value brought along an edge from `q`: a φ-node must exist, and its
block must reach `q`, so that some run visits it before. -/
def Val.placed (prog : Prog) (q : Nat) : Val → Bool
  | .phi z =>
    match prog.phis[z]? with
    | some ph => (prog.reachFrom ph.blk prog.n).contains q
    | none => false
  | _ => true

/-- One round of "may be nil": the φ-nodes that take, on some edge not
checked non-nil, the nil constant, a value from outside, or a φ-node already
found. -/
def Prog.mayNilStep (prog : Prog) (s : List Nat) : List Nat :=
  (List.range prog.phis.length).filter fun id =>
    match prog.phis[id]? with
    | some ph => ph.ops.any fun op =>
        (op.check != .notNil) &&
          (match op.val with
           | .nilC => true
           | .out => true
           | .lit => false
           | .phi j => s.contains j)
    | none => false

def Prog.mayNilSet (prog : Prog) : Nat → List Nat
  | 0 => []
  | r + 1 => prog.mayNilStep (prog.mayNilSet r)

/-- Some run may give this value as nil, or as a value from outside that a
check can make nil. A `u == nil` check on any other value cannot pass. -/
def Val.mayNil (prog : Prog) : Val → Bool
  | .nilC => true
  | .out => true
  | .lit => false
  | .phi j => (prog.mayNilSet prog.phis.length).contains j

/-- A check that `v == nil` held, on a value that no run makes nil, cannot
pass. The rule does not read that (the gap `dead_check_unsound` shows). -/
def Val.deadFree (prog : Prog) (v : Val) : Check → Bool
  | .isNil => v.mayNil prog
  | _ => true

/-- A φ-node is well formed: it takes one operand per edge of its block, and
each operand is placed where its edge comes from and has a check that can
pass. -/
def Phi.wf (prog : Prog) (ph : Phi) : Bool :=
  decide (ph.blk < prog.n)
  && decide (ph.ops.length = (prog.predsOf ph.blk).length)
  && (List.range ph.ops.length).all fun k =>
    match ph.ops[k]?, (prog.predsOf ph.blk)[k]? with
    | some op, some q => op.val.placed prog q && op.val.deadFree prog op.check
    | _, _ => false

/-- The model's well-formedness check. The generator tests it on every
program, and the soundness theorem assumes it. -/
def Prog.wf (prog : Prog) : Bool :=
  decide (0 < prog.n)
  && decide (prog.ret < prog.n)
  && (prog.predsOf 0).isEmpty
  && prog.preds.all (fun ps => ps.all fun p => decide (p < prog.n))
  && (List.range prog.n).all (fun b => (prog.reachFrom 0 prog.n).contains b)
  && prog.phis.all (Phi.wf prog)
  && prog.retV.placed prog prog.ret
  && prog.retV.deadFree prog prog.retCheck

end Molint.NilValue
