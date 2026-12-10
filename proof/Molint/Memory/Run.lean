import Molint.Memory.Model

/-!
# What the function does: runs, with memory

`Molint.Pairing.Run` defines a run as a walk of the graph, and a value as
what the latest visit of its block gives. This file adds the variables that
SSA does not lift, in the same way, and without the rule's help.

A run is a list of visits, the latest first. Its *trace* lists what the run
did, the latest first: for each visit, the `enter` of its block, which fixes
the φ-nodes of the block, then the block's events, each tagged with its
position. The trace is the only thing a value is read from:

* the value of a φ-node is the operand of the edge of the latest `enter` of
  its block, read in the trace as it was before that `enter`, then through
  the check on that edge;
* the value of a load is what the variable held where the latest execution
  of that load stood: the last store before it in the trace. A store is
  read where it happens: its operand is read in the trace as it was
  before the store, and then through the check on the store;
* a load of a variable that is not followed is a value from outside, so
  `unknown`, whatever was stored.

The trace is read from the latest event back, and every function below
recurses on it, so each is structural. No function here reads
`Rule.lean`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- One thing a run did. -/
inductive TEv where
  | enter (blk k : Nat)
  | allocU
  | allocS (zeroBad : Bool)
  | storeU (op : PRef) (chk : Check)
  | storeS (op : SRef)
  | loadU (blk idx : Nat)
  | loadS (blk idx : Nat)
  deriving DecidableEq, Repr

/-- The trace of one event of block `b`, at index `i`. -/
def Event.toT (b i : Nat) : Event → TEv
  | .allocU => .allocU
  | .allocS z => .allocS z
  | .storeU op chk => .storeU op chk
  | .storeS op => .storeS op
  | .loadU => .loadU b i
  | .loadS => .loadS b i

/-- The events of block `b`, the latest first. -/
def Prog.blockTrace (prog : Prog) (b : Nat) : List TEv :=
  ((prog.events b).mapIdx fun i e => e.toT b i).reverse

/-- The trace of a run, the latest first. The entry block is visited
first, with no `enter`. -/
def Prog.trace (prog : Prog) : List Visit → List TEv
  | [] => prog.blockTrace 0
  | v :: rest => prog.blockTrace v.blk ++ TEv.enter v.blk v.k :: prog.trace rest

/-- `path` is a walk of the graph from the entry, latest visit first. -/
inductive Valid (prog : Prog) : List Visit → Prop where
  | nil : Valid prog []
  | cons {v : Visit} {rest : List Visit} : Valid prog rest →
      (∃ e, (prog.edges v.blk)[v.k]? = some e ∧ e.pred = here rest) →
      Valid prog (v :: rest)

open Molint.Pairing in
mutual
/-- The value of a pointer operand in a trace. A φ-node or a load that the
trace never executed has none. -/
def Prog.evalP (prog : Prog) : List TEv → PRef → Option PV
  | _, .nilC => some .nilC
  | _, .lit => some .nonNil
  | _, .out => some .unknown
  | [], .phi _ => none
  | [], .load _ _ => none
  | .enter b k :: rest, .phi z =>
    if b = z then
      match (prog.edges z)[k]? with
      | some e => (prog.evalP rest e.uop).bind e.ucheck.apply
      | none => none
    else prog.evalP rest (.phi z)
  | .loadU b i :: rest, .load b' i' =>
    if b = b' ∧ i = i' then (if prog.fu then prog.memU rest else some .unknown)
    else prog.evalP rest (.load b' i')
  | _ :: rest, r => prog.evalP rest r
/-- What the pointer variable holds after the trace: the last store, read
where it happened. -/
def Prog.memU (prog : Prog) : List TEv → Option PV
  | [] => none
  | .allocU :: _ => some .nilC
  | .storeU op chk :: rest => (prog.evalP rest op).bind chk.apply
  | _ :: rest => prog.memU rest
end

mutual
def Prog.evalS (prog : Prog) : List TEv → SRef → Option SV
  | _, .bad => some .bad
  | _, .good => some .good
  | _, .out => some .unknown
  | [], .phi _ => none
  | [], .load _ _ => none
  | .enter b k :: rest, .phi z =>
    if b = z then
      match (prog.edges z)[k]? with
      | some e => prog.evalS rest e.sop
      | none => none
    else prog.evalS rest (.phi z)
  | .loadS b i :: rest, .load b' i' =>
    if b = b' ∧ i = i' then (if prog.fs then prog.memS rest else some .unknown)
    else prog.evalS rest (.load b' i')
  | _ :: rest, r => prog.evalS rest r
def Prog.memS (prog : Prog) : List TEv → Option SV
  | [] => none
  | .allocS true :: _ => some .bad
  | .allocS false :: _ => some .good
  | .storeS op :: rest => prog.evalS rest op
  | _ :: rest => prog.memS rest
end

/-- The pointer of a pair at the end of a trace: the reference, the check
read at its site, then the nil check that `flag` remembers. -/
def Prog.evalAlt (prog : Prog) (tr : List TEv) (ref : PRef) (check : Check) (flag : Bool) :
    Option PV :=
  ((prog.evalP tr ref).bind check.apply).bind fun v =>
    if flag then Check.isNil.apply v else some v

/-- `path` is a run that returns a nil pointer that the rule reports, with
the bad constant as the second result. -/
def Prog.Returns (prog : Prog) (path : List Visit) : Prop :=
  Valid prog path ∧ here path = prog.ret ∧
  (∃ v, prog.evalAlt (prog.trace path) prog.retP prog.retCheck false = some v
    ∧ v.reportable = true) ∧
  prog.evalS (prog.trace path) prog.retS = some .bad

end Molint.Memory
