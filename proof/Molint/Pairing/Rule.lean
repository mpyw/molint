import Molint.Pairing.Model

/-!
# The rule: `flow.Pair`

A port of `Pair` and `pair` in internal/flow/pair.go, for results that are
φ-nodes, constants and values from outside. Loads of variables that SSA does
not lift (`pairStores`, `pairStoresOnEdge`) are not in this slice.

The Go code keeps a pair as two `pairAlt`s: a value, the sites where its
nil checks are read, and `checkedNil`. Here an `Alt` keeps the check of the
one site where the value was read, and `Prog.wf` makes that the only one.
Go also appends the site of each edge it passes to a value defined before
the block (`pairDefinedBefore`), where a check on the way may still say
something. The model has a check only on the edge slot of the operand that
edge brings, so a value carried along an edge is not tested there. The
differential test holds that to the real SSA: it skips a program in which
any other pointer value has a check on any edge.

Go also keeps the `seen` set of pairs already judged, so that a loop ends.
`seen` is a set of keys of `(p, g, checkedNil)`. It only prunes: a pair that
is `seen` is either finished, and false, or on the way down, and its edges
are tried by the call above. So the verdict is whether some chain of steps
reaches a pair that is bad on both sides, and `seen` only bounds the work.
`fuel` bounds the depth of the recursion in place of `seen`'s termination
argument. The soundness theorem holds for any `fuel`. `Prog.fuel` gives it
enough: `pairGo_search` shows the depth is never used up, which the
completeness theorem needs.
-/

namespace Molint.Pairing

/-- `pairAlt`: a value of `u` along an edge, what its site's check says,
and whether a φ it was read from was checked to be nil on the way. -/
structure Alt where
  ref : PRef
  check : Check
  flag : Bool
  deriving DecidableEq, Repr

/-- `pairSettle` for `u`. A check that `u != nil` stops the pair (`true`).
A check that `u == nil` on a φ is remembered in `flag`, and the φ is still
taken apart, so that an edge whose value cannot be nil stays non-nil. On
anything else it makes the value the constant nil. -/
def Alt.settle (a : Alt) : Alt × Bool :=
  match a.check with
  | .absent => (a, false)
  | .notNil => (a, true)
  | .isNil =>
    match a.ref with
    | .phi _ => ({ a with check := .absent, flag := true }, false)
    | _ => ({ ref := .nilC, check := .absent, flag := a.flag }, false)

/-- `pairMayBeNil`: an allocation is never nil. -/
def PRef.mayBeNil : PRef → Bool
  | .lit => false
  | _ => true

/-- `pairBad` for `u`, where it is no φ any more. -/
def Alt.isBad (a : Alt) : Bool :=
  a.ref == .nilC || (a.flag && a.ref.mayBeNil)

/-- `Is` for the second result: the nil error and `true` are the bad
constants. -/
def SRef.isBad : SRef → Bool
  | .bad => true
  | _ => false

/-- The φ of `g` if `g` is one, else the φ of `p`. -/
def blockOf (p : Alt) (g : SRef) : Option Nat :=
  match g with
  | .phi z => some z
  | _ =>
    match p.ref with
    | .phi z => some z
    | _ => none

/-- `pairBlock` (internal/flow/pair.go): the block whose edges `pair` takes
next, the block of the φ that comes last. Where `p` and `g` are φs of
different blocks and the block of `g` dominates that of `p`, the block of
`p`. Else `blockOf`. -/
def Prog.pairBlock (prog : Prog) (p : Alt) (g : SRef) : Option Nat :=
  match p.ref, g with
  | .phi w, .phi z => if z ≠ w ∧ prog.dominates z w = true then some w else some z
  | _, _ => blockOf p g

/-- `pairStep` for `u` along edge `k` into `blk`: a φ of `blk` gives its
operand on that edge, with the check on it. Any other value is as it was. -/
def Alt.step (prog : Prog) (blk k : Nat) (a : Alt) : Alt :=
  match a.ref with
  | .phi z =>
    if z = blk then
      match (prog.edges blk)[k]? with
      | some e => { ref := e.uop, check := e.ucheck, flag := a.flag }
      | none => a
    else a
  | _ => a

/-- `pairStep` for the second result. -/
def SRef.step (prog : Prog) (blk k : Nat) (g : SRef) : SRef :=
  match g with
  | .phi z =>
    if z = blk then
      match (prog.edges blk)[k]? with
      | some e => e.sop
      | none => g
    else g
  | _ => g

/-- The key of `pairKey`. -/
abbrev Key := PRef × SRef × Bool

/-- The edges `k :: ks` of `blk`, in order, as the `for` loop of `pair`
tries them. `rec` is the recursive call. The first edge whose pair is
reported ends the loop, and `seen` goes on from each call to the next. -/
def edgeLoop (rec : List Key → Alt → SRef → Bool × List Key) (prog : Prog)
    (blk : Nat) (p : Alt) (g : SRef) : List Nat → List Key → Bool × List Key
  | [], seen => (false, seen)
  | k :: ks, seen =>
    let r := rec seen (p.step prog blk k) (g.step prog blk k)
    if r.1 then (true, r.2) else edgeLoop rec prog blk p g ks r.2

/-- `pair`. Reports whether some path makes `p` bad and `g` bad at once. -/
def pairGo (prog : Prog) : Nat → List Key → Alt → SRef → Bool × List Key
  | 0, seen, _, _ => (false, seen)
  | fuel + 1, seen, p0, g =>
    let s := p0.settle
    if s.2 then (false, seen)
    else
      let p := s.1
      match prog.pairBlock p g with
      | none => (p.isBad && g.isBad, seen)
      | some blk =>
        let key : Key := (p.ref, g, p.flag)
        if key ∈ seen then (false, seen)
        else edgeLoop (pairGo prog fuel) prog blk p g
          (List.range (prog.edges blk).length) (key :: seen)

/-- Enough depth: each call that recurses adds a key that is new, and there
are at most `2 (n + 3)²` of them. -/
def Prog.fuel (prog : Prog) : Nat := 2 * (prog.n + 3) * (prog.n + 3) + 2

/-- What `return-nil` says of the return of `prog`: the return judged at
its own site, where `retCheck` is what the branches on the way say. -/
def Prog.reports (prog : Prog) : Bool :=
  (pairGo prog prog.fuel []
    { ref := prog.retP, check := prog.retCheck, flag := false } prog.retS).1

end Molint.Pairing
