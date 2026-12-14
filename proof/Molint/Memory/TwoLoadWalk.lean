import Molint.Memory.Sat

/-!
# The walk of `pairStoresFrom`, as a path of blocks

`Prog.walkFrom` (Rule.lean) walks back from the later load, block by block,
with a state (`WState`) that the scan of each block (`Prog.scanState`)
updates. It keeps a set of states it has entered and a fuel, so that it ends.
This file forgets both: `Prog.Found` is the path of blocks the walk took to a
pair of stores, and `Prog.walkFrom_found` says that a walk that returns true
took such a path, and handed `judge` the pair it found.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The walk from state `s`, standing before event `end_` of block `s.b`, finds the
store `ld` into the later load's variable and the store `ed` into the earlier one's:
the scan of `s.b` finds both, or the walk goes on from a predecessor of `s.b` with the
state the scan left. -/
inductive Prog.Found (prog : Prog) (la ea : Var) (el : Pos) (ld ed : Pos) : WState → Nat → Prop where
  | here {s : WState} {end_ : Nat} :
      (prog.scanState la ea el s.b s end_).ld = some ld →
      (prog.scanState la ea el s.b s end_).ed = some ed →
      Prog.Found prog la ea el ld ed s end_
  | step {s : WState} {end_ p : Nat} : p ∈ prog.preds s.b →
      Prog.Found prog la ea el ld ed { prog.scanState la ea el s.b s end_ with b := p } (prog.len p) →
      Prog.Found prog la ea el ld ed s end_

/-- The scan of a block leaves the block of the state as it was. -/
theorem Prog.scanState_b (prog : Prog) (la ea : Var) (el : Pos) (b : Nat) :
    ∀ (i : Nat) (s : WState), (prog.scanState la ea el b s i).b = s.b
  | 0, _ => rfl
  | i + 1, s => by
    unfold Prog.scanState
    split
    · rfl
    · split
      · exact Prog.scanState_b prog la ea el b i _
      · simp only []
        rw [Prog.scanState_b prog la ea el b i]
        split <;> split <;> rfl

/-- The loop over the predecessors returns true only when the walk from one of them does. -/
theorem predsLoop_true {rec : WState → Nat → List WState → List Key → Bool × List WState × List Key}
    {s : WState} {len : Nat → Nat} :
    ∀ (ps : List Nat) (ws : List WState) (ks : List Key), (predsLoop rec s len ps ws ks).1 = true →
      ∃ p ∈ ps, ∃ ws' ks', (rec { s with b := p } (len p) ws' ks').1 = true
  | [], _, _, h => by simp [predsLoop] at h
  | p :: ps, ws, ks, h => by
    unfold predsLoop at h
    simp only [] at h
    split at h
    · obtain ⟨q, hq, ws', ks', h'⟩ := predsLoop_true ps ws ks h
      exact ⟨q, List.mem_cons_of_mem _ hq, ws', ks', h'⟩
    · split at h
      · exact ⟨p, List.mem_cons_self .., _, _, by assumption⟩
      · obtain ⟨q, hq, ws', ks', h'⟩ := predsLoop_true ps _ _ h
        exact ⟨q, List.mem_cons_of_mem _ hq, ws', ks', h'⟩

/-- **A walk that returns true found a pair of stores, and `judge` said true of it.** -/
theorem Prog.walkFrom_found (prog : Prog) (la ea : Var) (el : Pos)
    (judge : List Key → Bool → Pos → Pos → Bool × List Key) :
    ∀ (f : Nat) (s : WState) (end_ : Nat) (ws : List WState) (ks : List Key),
      (prog.walkFrom la ea el judge f s end_ ws ks).1 = true →
      ∃ o ld ed ks', (judge ks' o ld ed).1 = true ∧ prog.Found la ea el ld ed s end_
  | 0, _, _, _, _, h => by simp [Prog.walkFrom] at h
  | f + 1, s, end_, ws, ks, h => by
    simp only [Prog.walkFrom] at h
    have hb := prog.scanState_b la ea el s.b end_ s
    generalize hs : prog.scanState la ea el s.b s end_ = s' at h hb
    obtain ⟨b', ld?, ed?, ps'⟩ := s'
    simp only at hb
    subst hb
    have hstep : ∀ (ws : List WState) (ks : List Key),
        (predsLoop (prog.walkFrom la ea el judge f) ⟨s.b, ld?, ed?, ps'⟩ prog.len (prog.preds s.b) ws ks).1 = true →
        ∃ o ld ed ks', (judge ks' o ld ed).1 = true ∧ prog.Found la ea el ld ed s end_ := by
      intro ws ks h
      obtain ⟨p, hp, ws', ks', h'⟩ := predsLoop_true _ ws ks h
      obtain ⟨o, ld, ed, ks'', hj, hfd⟩ := Prog.walkFrom_found prog la ea el judge f _ _ ws' ks' h'
      exact ⟨o, ld, ed, ks'', hj, .step hp (by rw [hs]; exact hfd)⟩
    cases ld? with
    | none => exact hstep ws ks h
    | some ld =>
      cases ed? with
      | none => exact hstep ws ks h
      | some ed => exact ⟨_, ld, ed, ks, h, .here (by rw [hs]) (by rw [hs])⟩

end Molint.Memory
