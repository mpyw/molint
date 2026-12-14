import Molint.Memory.Run

/-!
# The rule over memory: `flow.Pair` with loads

A port of `Pair` and `pair` in internal/flow/pair.go, now with loads of a
variable that SSA does not lift. `Molint.Pairing.Rule` ports the part for
φ-nodes and constants. This file ports all of it, so that a program with
no event is read exactly as there:

* `pairStep` reads a load of a followed variable that the block of the φ
  dominates as the stores that reach it along one edge
  (`Prog.storesOnEdge`, `pairStoresOnEdge`);
* `pairStores` reads two loads of followed variables along each path back
  to the stores they read, in both orders when neither load comes first
  (`pairLoadBefore`, `pairStoresFrom`);
* `pairBad` judges a load that is paired with a constant as the stores
  that reach it, whole (`Tracer.Is`, `Tracer.load`).

Go keeps the `seen` set of pairs already judged, so that a loop ends. It
only prunes, as in `Molint.Pairing.Rule`. Here too `fuel` bounds the depth.
The walks over blocks (`storesWalk`, `edgeWalk`, `walkFrom`) keep their own
sets of what they visited, as Go does, and a fuel that is more than they can
use.

The data of each ported function is the position of an event. A store is
Go's `storeDef`: its value, its block and the instruction. Here the
position gives all three, so two stores are the same when their positions
are, as in `storeDef`'s `==`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Reading the stores of a variable -/

/-- `storeScan` with no stop (internal/flow/store.go:77): the index of the
last store into `v` in block `b` before event `end`. -/
def Prog.lastStore (prog : Prog) (v : Var) (b end_ : Nat) : Option Nat :=
  ((List.range end_).reverse).find? fun i => prog.stores v ⟨b, i⟩

/-- The `walk` of `storesUntil` (internal/flow/store.go:46), with no stop:
the stores into `v` that reach event `end_` of block `b`. A path is cut at
its last store. `seen` holds the blocks that were entered, and `out` the
stores found, in the order the walk finds them. -/
def Prog.storesWalk (prog : Prog) (v : Var) :
    Nat → Nat → Nat → List Nat → List Pos → List Nat × List Pos
  | 0, _, _, seen, out => (seen, out)
  | f + 1, b, end_, seen, out =>
    match prog.lastStore v b end_ with
    | some i => (seen, out ++ [⟨b, i⟩])
    | none =>
      (prog.preds b).foldl (fun (acc : List Nat × List Pos) p =>
        if p ∈ acc.1 then acc
        else prog.storesWalk v f p (prog.len p) (p :: acc.1) acc.2) (seen, out)

/-- `storesBefore` (internal/flow/store.go:34): the stores into `v` that
reach event `end_` of block `b`. -/
def Prog.storesBefore (prog : Prog) (v : Var) (b end_ : Nat) : List Pos :=
  (prog.storesWalk v (prog.n + 1) b end_ [] []).2

/-- `storesReaching` (internal/flow/store.go:25): the stores into `v` that
reach the load at `p`. -/
def Prog.storesReaching (prog : Prog) (v : Var) (p : Pos) : List Pos :=
  prog.storesBefore v p.blk p.idx

/-- The `walk` of `pairStoresOnEdge` (internal/flow/pair.go:141). It goes
back from the load and stops at `blk`, where it records that some path
brought nothing of its own. -/
def Prog.edgeWalk (prog : Prog) (v : Var) (blk : Nat) :
    Nat → Nat → Nat → List Nat → List Pos → Bool → List Nat × List Pos × Bool
  | 0, _, _, seen, out, entry => (seen, out, entry)
  | f + 1, b, end_, seen, out, entry =>
    match prog.lastStore v b end_ with
    | some i => (seen, out ++ [⟨b, i⟩], entry)
    | none =>
      if b = blk then (seen, out, true)
      else
        (prog.preds b).foldl (fun (acc : List Nat × List Pos × Bool) p =>
          if p ∈ acc.1 then acc
          else prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2)
          (seen, out, entry)

/-- `pairStoresOnEdge` (internal/flow/pair.go:136): the stores into `v` that
reach the load at `p` on a path that enters `blk` along its `k`-th edge.
`blk` dominates the load. A path that reaches `blk` with no store on the way
reads what reaches the end of `blk`'s `k`-th predecessor. -/
def Prog.storesOnEdge (prog : Prog) (v : Var) (p : Pos) (blk k : Nat) : List Pos :=
  let r := prog.edgeWalk v blk (prog.n + 1) p.blk p.idx [] [] false
  if r.2.2 then
    match (prog.preds blk)[k]? with
    | some q => r.2.1 ++ prog.storesBefore v q (prog.len q)
    | none => r.2.1
  else r.2.1

/-! ## The pair -/

/-- `pairAlt`: a value of `u` along an edge, what its site's check says,
and whether a φ it was read from was checked to be nil on the way. -/
structure Alt where
  ref : PRef
  check : Check
  flag : Bool
  deriving DecidableEq, Repr

/-- `pairSettle` for `u` (internal/flow/pair.go:82). A check that
`u != nil` stops the pair (`true`). A check that `u == nil` on a φ is
remembered in `flag`, and the φ is still taken apart. On anything else it
makes the value the constant nil. -/
def Alt.settle (a : Alt) : Alt × Bool :=
  match a.check with
  | .absent => (a, false)
  | .notNil => (a, true)
  | .isNil =>
    match a.ref with
    | .phi _ => ({ a with check := .absent, flag := true }, false)
    | _ => ({ ref := .nilC, check := .absent, flag := a.flag }, false)

/-- `pairMayBeNil` (internal/flow/pair.go:102): an allocation is never nil.
A load may be. -/
def PRef.mayBeNil : PRef → Bool
  | .lit => false
  | _ => true

/-- The φ of `g` if `g` is one, else the φ of `p`. -/
def blockOf (p : Alt) (g : SRef) : Option Nat :=
  match g with
  | .phi z => some z
  | _ =>
    match p.ref with
    | .phi z => some z
    | _ => none

/-- `pairBlock` (internal/flow/pair.go): the block whose edges `pair` takes
next. When `later` holds, both values are read at one point, and the block
of the φ that comes last goes first: where `p` and `g` are φs of different
blocks and the block of `g` dominates that of `p`, the block of `p`. Else
`blockOf`, as for every pair before issue #65. -/
def Prog.pairBlock (prog : Prog) (later : Bool) (p : Alt) (g : SRef) : Option Nat :=
  match p.ref, g with
  | .phi w, .phi z => if later ∧ z ≠ w ∧ prog.dominates z w = true then some w else some z
  | _, _ => blockOf p g

/-- The key of `pairKey`. -/
abbrev Key := PRef × SRef × Bool

/-- `pairFollowedLoad` (internal/flow/pair.go:176): the position of the
load that a reference is, when its variable is followed. -/
def Prog.followedP (prog : Prog) : PRef → Option Pos
  | .load b i => if prog.fu then some ⟨b, i⟩ else none
  | _ => none

def Prog.followedS (prog : Prog) : SRef → Option Pos
  | .load b i => if prog.fs then some ⟨b, i⟩ else none
  | _ => none

/-- `pairStep` for `u` along edge `k` into `blk` (internal/flow/pair.go:115).
A φ of `blk` gives its edge. A load of a followed variable that `blk`
dominates gives the stores that reach it along that edge, one alternative
per store, each with the check at the store. Any other value is the same on
the edge. -/
def Prog.stepP (prog : Prog) (blk k : Nat) (a : Alt) : List Alt :=
  match a.ref with
  | .phi z =>
    if z = blk then
      match (prog.edges blk)[k]? with
      | some e => [{ ref := e.uop, check := e.ucheck, flag := a.flag }]
      | none => [a]
    else [a]
  | .load b i =>
    if prog.fu && prog.dominates blk b then
      (prog.storesOnEdge .u ⟨b, i⟩ blk k).filterMap fun d =>
        (prog.storedU d).map fun (op, chk) => { ref := op, check := chk, flag := a.flag }
    else [a]
  | _ => [a]

/-- `pairStep` for the second result. -/
def Prog.stepS (prog : Prog) (blk k : Nat) (g : SRef) : List SRef :=
  match g with
  | .phi z =>
    if z = blk then
      match (prog.edges blk)[k]? with
      | some e => [e.sop]
      | none => [g]
    else [g]
  | .load b i =>
    if prog.fs && prog.dominates blk b then
      (prog.storesOnEdge .s ⟨b, i⟩ blk k).filterMap prog.storedS
    else [g]
  | _ => [g]

/-- `pairLoadBefore` (internal/flow/pair.go:210): `x` comes before `y` on
every path to `y`. -/
def Prog.loadBefore (prog : Prog) (x y : Pos) : Bool :=
  if x.blk = y.blk then decide (x.idx < y.idx) else prog.dominates x.blk y.blk

/-! ## Two loads along one path -/

/-- The state of `pairStoresFrom`'s walk (internal/flow/pair.go:221): the
block, the last store found into each variable, and whether the walk has
passed back over the earlier load. A store that is not found yet is `none`. -/
structure WState where
  b : Nat
  ld : Option Pos
  ed : Option Pos
  passed : Bool
  deriving DecidableEq, Repr

/-- The `for` loop of `walk` in `pairStoresFrom`: the events of block `b`
before `i`, the latest first. It stops when both stores are found. A store
into the earlier load's variable counts only once the walk has passed back
over that load. -/
def Prog.scanState (prog : Prog) (la ea : Var) (el : Pos) (b : Nat) :
    WState → Nat → WState
  | s, 0 => s
  | s, i + 1 =>
    if s.ld.isSome && s.ed.isSome then s
    else if (⟨b, i⟩ : Pos) = el then prog.scanState la ea el b { s with passed := true } i
    else
      let s1 := if s.ld.isNone && prog.stores la ⟨b, i⟩ then { s with ld := some ⟨b, i⟩ } else s
      let s2 := if s1.passed && s1.ed.isNone && prog.stores ea ⟨b, i⟩
        then { s1 with ed := some ⟨b, i⟩ } else s1
      prog.scanState la ea el b s2 i

/-- `for k, x in l { r := step seen x; if r.1 { return true }; seen = r.2 }`:
the first element whose call is true, with the `seen` set going on from each
call to the next. -/
def firstTrue {α : Type} (step : List Key → α → Bool × List Key) :
    List α → List Key → Bool × List Key
  | [], ks => (false, ks)
  | x :: xs, ks =>
    let r := step ks x
    if r.1 then r else firstTrue step xs r.2

/-- The predecessors loop of `walk`: each predecessor whose state is new is
marked, and walked. `rec` is the walk. -/
def predsLoop (rec : WState → Nat → List WState → List Key → Bool × List WState × List Key)
    (s : WState) (len : Nat → Nat) :
    List Nat → List WState → List Key → Bool × List WState × List Key
  | [], ws, ks => (false, ws, ks)
  | p :: ps, ws, ks =>
    let n : WState := { s with b := p }
    if n ∈ ws then predsLoop rec s len ps ws ks
    else
      let r := rec n (len p) (n :: ws) ks
      if r.1 then r else predsLoop rec s len ps r.2.1 r.2.2

/-- The `walk` of `pairStoresFrom`. `judge` is called with the `seen` set of
pairs, whether the two stores were found in one visit of a block (in the
scan of this call, with neither found before it), and the last store of each
variable that the walk found. -/
def Prog.walkFrom (prog : Prog) (la ea : Var) (el : Pos)
    (judge : List Key → Bool → Pos → Pos → Bool × List Key) :
    Nat → WState → Nat → List WState → List Key → Bool × List WState × List Key
  | 0, _, _, ws, ks => (false, ws, ks)
  | f + 1, s0, end_, ws, ks =>
    let s := prog.scanState la ea el s0.b s0 end_
    match s.ld, s.ed with
    | some ld, some ed =>
      let r := judge ks (s0.ld.isNone && s0.ed.isNone) ld ed
      (r.1, ws, r.2)
    | _, _ =>
      predsLoop (prog.walkFrom la ea el judge f) s prog.len (prog.preds s.b) ws ks

/-- How many states a walk can enter, which is more than its depth. -/
def Prog.walkFuel (prog : Prog) : Nat := 2 * prog.n * (prog.size + 1) * (prog.size + 1) + 2

/-- `pairStoresFrom` (internal/flow/pair.go:220): walks back from the later
load `ll` of `la`, past the earlier load `el` of `ea`, and hands `judge` the
last store into each variable before its own load, along each path. -/
def Prog.storesFrom (prog : Prog) (la ea : Var) (ll el : Pos)
    (judge : List Key → Bool → Pos → Pos → Bool × List Key) (ks : List Key) : Bool × List Key :=
  let r := prog.walkFrom la ea el judge prog.walkFuel ⟨ll.blk, none, none, false⟩ ll.idx [] ks
  (r.1, r.2.2)

/-- `pairStores` (internal/flow/pair.go:197). Where one load comes first on
every path to the other, the walk starts at the later one. Where neither
does, both orders are walked. `judge ks one pd gd` is the pair of the stores
into `u` and into `s`, and `one` whether the walk found them in one visit of
a block. -/
def Prog.pairStores (prog : Prog) (judge : List Key → Bool → Pos → Pos → Bool × List Key)
    (pl gl : Pos) (ks : List Key) : Bool × List Key :=
  let r1 := if !prog.loadBefore pl gl then prog.storesFrom .u .s pl gl judge ks else (false, ks)
  if r1.1 then r1
  else if !prog.loadBefore gl pl then
    prog.storesFrom .s .u gl pl (fun ks one gd pd => judge ks one pd gd) r1.2
  else (false, r1.2)

/-! ## A value, whole -/

/-- `Tracer.Is` on the pointer (internal/flow/tracer.go:55): whether the
value may be nil on some path. A check at the site decides first. A φ is
judged at each of its edges, and one that is being judged is not bad (a
loop brings only what the other edges bring). A load of a followed variable
is bad when a store that reaches it is (`Tracer.load`), and one that is
being judged is not bad (a store back of it brings only what the other
stores bring). `vis` holds the φs being judged, and `lv` the loads. -/
def Prog.isP (prog : Prog) : Nat → List Nat → List Pos → PRef → Check → Bool
  | 0, _, _, _, _ => false
  | f + 1, vis, lv, r, chk =>
    match chk with
    | .notNil => false
    | .isNil => true
    | .absent =>
      match r with
      | .nilC => true
      | .lit => false
      | .out => false
      | .phi z =>
        if z ∈ vis then false
        else (prog.edges z).any fun e => prog.isP f (z :: vis) lv e.uop e.ucheck
      | .load b i =>
        if (⟨b, i⟩ : Pos) ∈ lv then false
        else prog.fu && (prog.storesReaching .u ⟨b, i⟩).any fun d =>
          match prog.storedU d with
          | some (op, chk') => prog.isP f vis (⟨b, i⟩ :: lv) op chk'
          | none => false

/-- `Tracer.Is` on the second result. -/
def Prog.isS (prog : Prog) : Nat → List Nat → List Pos → SRef → Bool
  | 0, _, _, _ => false
  | f + 1, vis, lv, r =>
    match r with
    | .bad => true
    | .good => false
    | .out => false
    | .phi z =>
      if z ∈ vis then false
      else (prog.edges z).any fun e => prog.isS f (z :: vis) lv e.sop
    | .load b i =>
      if (⟨b, i⟩ : Pos) ∈ lv then false
      else prog.fs && (prog.storesReaching .s ⟨b, i⟩).any fun d =>
        match prog.storedS d with
        | some op => prog.isS f vis (⟨b, i⟩ :: lv) op
        | none => false

/-- How deep a value is judged. -/
def Prog.wholeFuel (prog : Prog) : Nat := (prog.n + 2) * (prog.size + 2)

/-- `pairBad` for `u` (internal/flow/pair.go:96), where it is no φ any
more. A value read from a φ checked to be nil is nil when it can be. -/
def Prog.badP (prog : Prog) (a : Alt) : Bool :=
  prog.isP prog.wholeFuel [] [] a.ref .absent || (a.flag && a.ref.mayBeNil)

/-- `pairBad` for the second result. -/
def Prog.badS (prog : Prog) (g : SRef) : Bool := prog.isS prog.wholeFuel [] [] g

/-! ## The recursion -/

/-- The edges `ks` of `blk`, in order, as the `for` loop of `pair` tries
them: each alternative of `p` along the edge, and each of `g`. `rec` is the
recursive call. -/
def edgeLoop (rec : List Key → Alt → SRef → Bool × List Key) (prog : Prog)
    (blk : Nat) (p : Alt) (g : SRef) (ks : List Nat) (seen : List Key) : Bool × List Key :=
  firstTrue (fun seen k =>
    firstTrue (fun seen pa =>
      firstTrue (fun seen ga => rec seen pa ga) (prog.stepS blk k g) seen)
      (prog.stepP blk k p) seen) ks seen

/-- `pair` (internal/flow/pair.go:28). Reports whether some path makes `p`
bad and `g` bad at once. `later` says that both are read at one point
(`Prog.pairBlock`). Two stores that the walk of `pairStores` found in
different visits of blocks may be of different rounds, and their pair is
judged with `later` false, with a `seen` set of its own. -/
def pairGo (prog : Prog) : Bool → Nat → List Key → Alt → SRef → Bool × List Key
  | _, 0, seen, _, _ => (false, seen)
  | later, fuel + 1, seen, p0, g =>
    let s := p0.settle
    if s.2 then (false, seen)
    else
      let p := s.1
      match prog.pairBlock later p g with
      | some blk =>
        let key : Key := (p.ref, g, p.flag)
        if key ∈ seen then (false, seen)
        else edgeLoop (pairGo prog later fuel) prog blk p g
          (List.range (prog.edges blk).length) (key :: seen)
      | none =>
        match prog.followedP p.ref, prog.followedS g with
        | some pl, some gl =>
          let key : Key := (p.ref, g, p.flag)
          if key ∈ seen then (false, seen)
          else prog.pairStores (fun seen one pd gd =>
            match prog.storedU pd, prog.storedS gd with
            | some (op, chk), some sop =>
              if later && !one then
                ((pairGo prog false fuel [] { ref := op, check := chk, flag := p.flag } sop).1, seen)
              else pairGo prog later fuel seen { ref := op, check := chk, flag := p.flag } sop
            | _, _ => (false, seen)) pl gl (key :: seen)
        | _, _ => (prog.badP p && prog.badS g, seen)

/-- Enough depth: each call that goes on adds a pair that is new, and there
are at most `2 (n + 3 + e)²` of them, for `e` events. -/
def Prog.fuel (prog : Prog) : Nat :=
  4 * (prog.n + 3 + prog.size) * (prog.n + 3 + prog.size) + 8

/-- What `return-nil` says of the return of `prog`: the return judged at
its own site, where `retCheck` is what the branches on the way say. -/
def Prog.reports (prog : Prog) : Bool :=
  (pairGo prog true prog.fuel []
    { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS).1

end Molint.Memory
