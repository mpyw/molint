import Molint.Memory.Rule

/-!
# The programs the memory rule is held to

`Prog.wf` is the class of programs the differential test holds to the
claim that the rule reports a return exactly when some run returns the
pair. It is decidable, and the generator checks it on every program. It is
a conjunction of named clauses (`Prog.wfParts`), so that the test can say
which clause a program fails, and the counterexample theorems of
`Counter.lean` show that the clauses with a cost are needed.

That the rule is **sound** on this class is proved (`Prog.reports_sound`,
`SoundMain.lean`): a report means that some run returns the pair. That it is
**complete** is proved too (`Prog.reports_complete`, `Complete.lean`): a run that
returns the pair is reported. So on this class the rule reports exactly when some
run returns the pair (`Prog.reports_iff`). The differential test still compares the
verdict of the port with a bounded search over runs (`Prog.search`, proved sound in
`Search.lean`) on every program that passes `Prog.wf`, which holds the Go rule to the
same claim (INVARIANTS.md, rows M5 and M6).

The clauses are of two kinds.

**The shape of a program of go/ssa.** These state what the builder of SSA
makes, and are held by the differential test, which reads every program
from real SSA:

* `shape`: block 0 is the entry, no block is unreachable, and every edge
  comes from a block;
* `placed`: a value an edge, a store or the return takes is defined before
  it: a φ-node of its variable in a block that dominates it, and a load at a
  load event of its variable, in a block that dominates it, and earlier in its
  own block;
* `alloc`: a variable in memory has one `Alloc`, the first event of its
  variable, in the entry block, and a variable that is not in memory has no
  event.

**The class the rule is sound on.** Outside it the rule reports a program
that no run returns, and each clause below has such a program in
`Counter.lean` or `CounterWf.lean`:

* `coherent`: the φ-nodes of `u` and of `s` that one edge brings, and the
  ones the return reads, are φ-nodes of one block, as in `Molint.Pairing`;
* `deadCheck`: a check that `u == nil` is never put on an `&T{}`, and never
  on a load, which the rule takes for the constant nil whatever the stores
  say (`load_check_unsound`);
* `loadOperand`: a load is read only at the return. No φ-node and no store
  takes a load as an operand, since the rule judges such a load on its own
  while the other value of the pair is found on one path
  (`load_operand_unsound`, `restore_unsound`);
* `phiAfterStore`: a φ-node that a φ-node or a store takes as an operand is
  of a block that no store comes before, except the stores of the entry
  block, which every run makes first (`phi_after_store_unsound`): the rule
  reads the φ-node's edges without asking which arm the stored value came
  from. A loop that stores and has a φ-node is a case of it;
* `constOps`: every store takes a constant: `nil`, `&T{}` or a value from
  outside for the pointer, the nil error, a good error or a value from outside
  for the second result. A store of a φ-node or of a load takes a value that
  depends on the run, which the rule reads on the path it walks to the store
  (`store_phis_incoherent_unsound`, `restore_unsound`,
  `phi_after_store_unsound`).
-/

namespace Molint.Memory

open Molint.Pairing (Check)

/-- `a` reaches `b`, by any number of edges. -/
def Prog.reaches (prog : Prog) (a b : Nat) : Bool := (prog.reachFrom none a prog.n).contains b

/-- `b` is on a cycle. -/
def Prog.onCycle (prog : Prog) (b : Nat) : Bool :=
  (List.range prog.n).any fun c => (prog.edges c).any (fun e => e.pred == b) && prog.reaches c b

def Event.isStore : Event → Bool
  | .storeU _ _ => true
  | .storeS _ => true
  | _ => false

/-- The block stores into a variable, apart from the `Alloc`. -/
def Prog.hasStore (prog : Prog) (b : Nat) : Bool := (prog.events b).any Event.isStore

/-- A pointer operand read at event `j` of block `b0` is placed. -/
def PRef.placedAt (prog : Prog) (b0 j : Nat) : PRef → Bool
  | .phi z => prog.hasU z && prog.dominates z b0
  | .load b i =>
    prog.eventAt ⟨b, i⟩ == some .loadU && prog.dominates b b0 && (b != b0 || decide (i < j))
  | _ => true

def SRef.placedAt (prog : Prog) (b0 j : Nat) : SRef → Bool
  | .phi z => prog.hasS z && prog.dominates z b0
  | .load b i =>
    prog.eventAt ⟨b, i⟩ == some .loadS && prog.dominates b b0 && (b != b0 || decide (i < j))
  | _ => true

def PRef.isLoad : PRef → Bool
  | .load _ _ => true
  | _ => false

def SRef.isLoad : SRef → Bool
  | .load _ _ => true
  | _ => false

/-- A check that `u == nil` on a value that cannot be nil, or on a load. -/
def PRef.deadFree : PRef → Check → Bool
  | .lit, .isNil => false
  | .load _ _, .isNil => false
  | _, _ => true

/-- Two results that are both φ-nodes are φ-nodes of one block. -/
def PRef.coh : PRef → SRef → Bool
  | .phi a, .phi b => a == b
  | _, _ => true

/-- The block of the φ-node a value is. -/
def PRef.phiBlock : PRef → List Nat
  | .phi z => [z]
  | _ => []

def SRef.phiBlock : SRef → List Nat
  | .phi z => [z]
  | _ => []

def Event.phiBlocks : Event → List Nat
  | .storeU op _ => op.phiBlock
  | .storeS op => op.phiBlock
  | _ => []

def Prog.chainedPhis (prog : Prog) : List Nat :=
  prog.blocks.flatMap fun blk =>
    (blk.edges.flatMap fun e => (if blk.hasU then e.uop.phiBlock else []) ++ (if blk.hasS then e.sop.phiBlock else []))
      ++ blk.events.flatMap Event.phiBlocks

def Prog.shapeOk (prog : Prog) : Bool :=
  decide (0 < prog.n) && decide (prog.ret < prog.n) && (prog.edges 0).isEmpty
    && !prog.hasU 0 && !prog.hasS 0
    && (List.range prog.n).all (fun b => prog.reaches 0 b)
    && (List.range prog.n).all fun b => (prog.edges b).all fun e => decide (e.pred < prog.n)

def Event.placed (prog : Prog) (b j : Nat) : Event → Bool
  | .storeU op _ => op.placedAt prog b j
  | .storeS op => op.placedAt prog b j
  | _ => true

def Prog.placedOk (prog : Prog) : Bool :=
  (List.range prog.n).all (fun b =>
    ((prog.edges b).all fun e =>
      (!prog.hasU b || e.uop.placedAt prog e.pred (prog.len e.pred))
      && (!prog.hasS b || e.sop.placedAt prog e.pred (prog.len e.pred)))
    && ((prog.events b).mapIdx fun j e => e.placed prog b j).all id)
  && prog.retP.placedAt prog prog.ret (prog.len prog.ret)
  && prog.retS.placedAt prog prog.ret (prog.len prog.ret)

/-- The `Alloc` of a variable is its first event, in the entry block, and
the only one. A variable with none has no event. -/
def Prog.allocOk (prog : Prog) (v : Var) : Bool :=
  let isAlloc : Event → Bool := fun e =>
    match v, e with
    | .u, .allocU => true
    | .s, .allocS _ => true
    | _, _ => false
  let mine : Event → Bool := fun e => e.stores v || e.loads v
  (prog.blocks.all fun blk => !(blk.events.any mine))
    || ((prog.events 0).filter mine).head?.map isAlloc == some true
      && ((prog.events 0).filter isAlloc).length == 1
      && (List.range prog.n).all fun b => b == 0 || !((prog.events b).any isAlloc)

def Prog.cohOk (prog : Prog) : Bool :=
  prog.retP.coh prog.retS
    && (List.range prog.n).all fun b =>
      (prog.edges b).all fun e => !(prog.hasU b && prog.hasS b) || e.uop.coh e.sop

def Prog.deadOk (prog : Prog) : Bool :=
  prog.retP.deadFree prog.retCheck
    && (List.range prog.n).all fun b =>
      ((prog.edges b).all fun e => !prog.hasU b || e.uop.deadFree e.ucheck)
      && (prog.events b).all fun
        | .storeU op chk => op.deadFree chk
        | _ => true

def Prog.loadOperandOk (prog : Prog) : Bool :=
  (List.range prog.n).all fun b =>
    ((prog.edges b).all fun e =>
      (!prog.hasU b || !e.uop.isLoad) && (!prog.hasS b || !e.sop.isLoad))
    && (prog.events b).all fun
      | .storeU op _ => !op.isLoad
      | .storeS op => !op.isLoad
      | _ => true

def Prog.phiAfterStoreOk (prog : Prog) : Bool :=
  prog.chainedPhis.all fun r =>
    (List.range prog.n).all fun s => !prog.hasStore s || s == 0 || s == r || !prog.reaches s r

/-- A pointer operand that is a constant: no φ-node and no load. -/
def PRef.isConst : PRef → Bool
  | .nilC => true
  | .lit => true
  | .out => true
  | _ => false

def SRef.isConst : SRef → Bool
  | .bad => true
  | .good => true
  | .out => true
  | _ => false

def Event.constOk : Event → Bool
  | .storeU op _ => op.isConst
  | .storeS op => op.isConst
  | _ => true

/-- Every store takes a constant: `nil`, `&T{}`, or a value from outside for the
pointer, and the nil error, a good error, or a value from outside for the second
result. -/
def Prog.constOpsOk (prog : Prog) : Bool := prog.blocks.all fun blk => blk.events.all Event.constOk

/-- Each clause of `Prog.wf`, by name. -/
def Prog.wfParts (prog : Prog) : List (String × Bool) :=
  [("shape", prog.shapeOk), ("placed", prog.placedOk), ("alloc", prog.allocOk .u && prog.allocOk .s),
   ("coherent", prog.cohOk), ("deadCheck", prog.deadOk), ("loadOperand", prog.loadOperandOk),
   ("phiAfterStore", prog.phiAfterStoreOk), ("constOps", prog.constOpsOk)]

def Prog.wf (prog : Prog) : Bool := prog.wfParts.all (·.2)

end Molint.Memory
