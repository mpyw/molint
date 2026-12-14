import Molint.Memory.SoundMain

/-!
# What the completeness proof of the memory rule is stated with

`Reaches` is the steps of the rule (`pairGo`, Rule.lean) with no `seen` set and no fuel:
settle the pair, and either judge it where no φ-node is left (`Prog.Leaf`), or take
one edge of the block of a φ-node, one alternative of each value along it
(`Prog.stepP`, `Prog.stepS`), and read the pair there.

`Prog.PS` says which pairs of stores `pairStores` can hand its judge: the walk back from
the later load, past the earlier one (`Prog.Found`, TwoLoadWalk.lean), in the order that
`pairLoadBefore` does not skip.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The walk of `pairStores` reaches the stores `pd` (into `u`) and `gd` (into `s`): it walks back
from the pointer's load `pl` past the second result's load `gl`, or the other way round, in an
order that `pairLoadBefore` does not skip. -/
def Prog.PS (prog : Prog) (pl gl pd gd : Pos) : Prop :=
  (prog.loadBefore pl gl = false ∧
      prog.Found .u .s gl pd gd ⟨pl.blk, none, none, false⟩ pl.idx) ∨
    (prog.loadBefore gl pl = false ∧
      prog.Found .s .u pl gd pd ⟨gl.blk, none, none, false⟩ gl.idx)

/-- What the judge of `pairStores` (in `pairGo`) says of a pair of stores: `pairGo` on the pair of
their constants. Where they are constants, one unit of fuel is all it takes. -/
def Prog.jv (prog : Prog) (flag : Bool) (pd gd : Pos) : Bool :=
  match prog.storedU pd, prog.storedS gd with
  | some (op, chk), some sop => (pairGo prog true 1 [] { ref := op, check := chk, flag := flag } sop).1
  | _, _ => false

/-- The judgement of a pair with no φ-node in it. Two loads of followed variables are walked
back to the stores they read. Anything else is judged whole. -/
def Prog.Leaf (prog : Prog) (p : Alt) (g : SRef) : Prop :=
  match prog.followedP p.ref, prog.followedS g with
  | some pl, some gl => ∃ pd gd, prog.PS pl gl pd gd ∧ prog.jv p.flag pd gd = true
  | _, _ => prog.badP p = true ∧ prog.badS g = true

/-- A pair is reported: the rule's steps, with no `seen` set and no fuel. -/
inductive Reaches (prog : Prog) : Alt → SRef → Prop where
  | done {p0 p : Alt} {g : SRef} : p0.settle = (p, false) → prog.pairBlock true p g = none →
      prog.Leaf p g → Reaches prog p0 g
  | step {p0 p pa : Alt} {g ga : SRef} {blk k : Nat} : p0.settle = (p, false) →
      prog.pairBlock true p g = some blk → k < (prog.edges blk).length →
      pa ∈ prog.stepP blk k p → ga ∈ prog.stepS blk k g → Reaches prog pa ga →
      Reaches prog p0 g

/-- The references of a pair name a φ-node of the variable, or a load event of the variable. This
is all the search needs of a pair: a finite number of them. -/
def PRef.InUniv (prog : Prog) : PRef → Prop
  | .phi z => prog.hasU z = true
  | .load b i => prog.eventAt ⟨b, i⟩ = some .loadU
  | _ => True

def SRef.InUniv (prog : Prog) : SRef → Prop
  | .phi z => prog.hasS z = true
  | .load b i => prog.eventAt ⟨b, i⟩ = some .loadS
  | _ => True

/-- A pair that `Inv` holds of is in the universe. -/
theorem Inv.inUniv {prog : Prog} {c : Nat} {p : Alt} {g : SRef} (h : Inv prog c p g) :
    p.ref.InUniv prog ∧ g.InUniv prog := by
  have hp := h.placedP
  have hg := h.placedS
  constructor
  · cases hr : p.ref <;> rw [hr] at hp <;> simp_all [PRef.Placed, PRef.InUniv]
  · cases hr : g <;> rw [hr] at hg <;> simp_all [SRef.Placed, SRef.InUniv]

end Molint.Memory
