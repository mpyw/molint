import Molint.Memory.Sat

/-!
# Two loads, walked back to the stores they read

`pairStores` pairs a load of the pointer with a load of the second result along each
path back to the stores they read. This is its soundness, given the soundness of
`pairGo` at the pairs of the two stored values.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

theorem pairStores_sound {prog : Prog} (hf : prog.WfFacts) (fuel : Nat)
    (ih : ∀ (seen : List Key) (p' : Alt) (g' : SRef) (c' : Nat), Inv prog c' p' g' →
      (pairGo prog fuel seen p' g').1 = true → Sat prog c' p' g')
    {c : Nat} {p : Alt} {g : SRef} (hpos : Inv prog c p g) (hck : p.check = .absent)
    {pl gl : Pos} (hpl : prog.followedP p.ref = some pl) (hgl : prog.followedS g = some gl)
    (seen : List Key)
    (h : (prog.pairStores (fun seen pd gd =>
        match prog.storedU pd, prog.storedS gd with
        | some (op, chk), some sop =>
          pairGo prog fuel seen { ref := op, check := chk, flag := p.flag } sop
        | _, _ => (false, seen)) pl gl seen).1 = true) :
    Sat prog c p g := by
  sorry

end Molint.Memory
