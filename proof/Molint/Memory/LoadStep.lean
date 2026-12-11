import Molint.Memory.Sat

/-!
# A step of the rule that reads a load along an edge

`Prog.stepP` and `Prog.stepS` read a load of a followed variable that the block
of the φ-node dominates as the stores that reach it along one edge. These two
lemmas say that a pair that holds where the edge comes from holds where the pair is read.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The pointer is the φ-node of `blk`, the second result a load that `blk` dominates. -/
theorem sat_of_step_gload {prog : Prog} (hf : prog.WfFacts) {c blk k b i : Nat} {p : Alt} {e : Edge}
    (hpos : Inv prog c p (.load b i)) (hck : p.check = .absent) (hp : p.ref = .phi blk)
    (hfs : prog.fs = true) (hdom : prog.dominates blk b = true)
    (hek : (prog.edges blk)[k]? = some e) {ga : SRef} (hga : ga ∈ prog.stepS blk k (.load b i))
    (hsat : Sat prog e.pred { ref := e.uop, check := e.ucheck, flag := p.flag } ga) :
    Sat prog c p (.load b i) := by
  sorry

/-- The second result is the φ-node of `blk`, the pointer a load that `blk` dominates. -/
theorem sat_of_step_pload {prog : Prog} (hf : prog.WfFacts) {c blk k b i : Nat} {p : Alt} {g : SRef}
    {e : Edge}
    (hpos : Inv prog c p g) (hck : p.check = .absent) (hg : g = .phi blk) (hpl : p.ref = .load b i)
    (hfu : prog.fu = true) (hdom : prog.dominates blk b = true)
    (hek : (prog.edges blk)[k]? = some e) {pa : Alt} (hpa : pa ∈ prog.stepP blk k p)
    (hsat : Sat prog e.pred pa e.sop) :
    Sat prog c p g := by
  sorry

end Molint.Memory
