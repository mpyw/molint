import Molint.Memory.SoundTerm
import Molint.Memory.TwoLoad
import Molint.Memory.Silent

/-!
# The memory rule is sound

`pairGo_sound`: a pair that the recursion of the rule reports holds at the block it is read
at, at every depth. `Prog.reports_sound`: on a program that passes `Prog.wf`, a report means
that some run returns a nil pointer that the rule reports, with the bad constant beside it.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- Settling the check keeps what the proof carries. -/
theorem inv_settle {prog : Prog} {c : Nat} {p0 p : Alt} {g : SRef} (hpos : Inv prog c p0 g)
    (h : p0.settle = (p, false)) : Inv prog c p g := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨hc, ⟨z, hz⟩, rfl⟩ | ⟨hc, hnp, rfl⟩
  · exact hpos
  · refine ⟨hpos.lt, hpos.placedP, hpos.placedS, hpos.coh, PRef.deadFree_absent _, ?_⟩
    intro _
    simp [hz, PRef.isLoad]
  · refine ⟨hpos.lt, trivial, hpos.placedS, ?_, rfl, ?_⟩
    · cases g <;> rfl
    · intro _
      rfl

/-- **The recursion of the rule is sound at every depth.** A pair it reports holds at the block
it is read at. -/
theorem pairGo_sound {prog : Prog} (hf : prog.WfFacts) :
    ∀ (later : Bool) (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef) (c : Nat),
      Inv prog c p g → (pairGo prog later fuel seen p g).1 = true → Sat prog c p g := by
  intro later fuel
  induction fuel generalizing later with
  | zero => intro seen p g c _ h; simp [pairGo] at h
  | succ fuel ih =>
    intro seen p0 g c hpos h
    -- a load of a variable that is not followed is never reported
    have hfs : ∀ b i, g = .load b i → prog.fs = true := by
      intro b i hg
      cases hfs : prog.fs
      · subst hg
        simp [pairGo_unfollowed_second hfs] at h
      · rfl
    have hfu0 : ∀ b i, p0.ref = .load b i → prog.fu = true := by
      intro b i hr
      cases hfu : prog.fu
      · exfalso
        cases hc : p0.check with
        | notNil => simp [pairGo, Alt.settle, hc] at h
        | isNil =>
          have := hpos.dead
          simp [hr, hc, PRef.deadFree] at this
        | absent =>
          have hfl : p0.flag = false := by
            cases hf' : p0.flag
            · rfl
            · have := hpos.flag hf'
              simp [hr, PRef.isLoad] at this
          simp [pairGo_unfollowed_pointer hfu later (fuel + 1) seen p0 g ⟨b, i, hr⟩ hc hfl] at h
      · rfl
    simp only [pairGo] at h
    rcases hs : p0.settle with ⟨p, nn⟩
    simp only [hs] at h
    by_cases hnn : nn = true
    · subst hnn
      simp at h
    have hnn' : nn = false := by simpa using hnn
    subst hnn'
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hck : p.check = .absent := settle_absent hs
    have hposs : Inv prog c p g := inv_settle hpos hs
    have hfu : ∀ b i, p.ref = .load b i → prog.fu = true := by
      intro b i hr
      rcases settle_ref hs with h' | ⟨h', _⟩
      · exact hfu0 b i (h' ▸ hr)
      · simp [h'] at hr
    have back : Sat prog c p g → Sat prog c p0 g := fun ⟨path, hv, hh, hr, hg⟩ =>
      ⟨path, hv, hh, settle_reported hs hpos.dead hr, hg⟩
    apply back
    rw [prog.pairBlock_coh hposs.coh] at h
    cases hb : blockOf p g with
    | none =>
      simp only [hb] at h
      obtain ⟨hng, hnp⟩ := blockOf_none hb
      -- two loads are judged by the walk, anything else whole
      cases hpf : prog.followedP p.ref with
      | none =>
        simp only [hpf] at h
        refine terminal_sound hf hposs hck hnp hng ?_ h
        left
        cases hr : p.ref with
        | load b i => simp [Prog.followedP, hr, hfu b i hr] at hpf
        | _ => rfl
      | some pl =>
        cases hgf : prog.followedS g with
        | none =>
          simp only [hpf, hgf] at h
          refine terminal_sound hf hposs hck hnp hng ?_ h
          right
          cases hg : g with
          | load b i => simp [Prog.followedS, hg, hfs b i hg] at hgf
          | _ => rfl
        | some gl =>
          simp only [hpf, hgf] at h
          by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
          · simp [hk] at h
          · simp only [hk, ite_false] at h
            exact pairStores_sound hf later fuel (fun l seen p' g' c' => ih l seen p' g' c') hposs hck hpf hgf _ h
    | some blk =>
      simp only [hb] at h
      by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
      · simp [hk] at h
      · simp only [hk, ite_false] at h
        obtain ⟨k, hkm, pa, hpa, ga, hga, s, hs'⟩ := edgeLoop_true h
        have hklt : k < (prog.edges blk).length := List.mem_range.mp hkm
        have hek : (prog.edges blk)[k]? = some (prog.edges blk)[k] :=
          List.getElem?_eq_getElem hklt
        exact sat_of_step hf hposs hck hb hek hfu hfs hpa hga
          (ih later s _ _ _ (inv_step hf hposs hb hek hfu hfs hpa hga) hs')

/-- **Soundness of the memory rule.** On a program that passes `Prog.wf`, a report means that
some run returns a nil pointer with the bad constant as the second result. -/
theorem Prog.reports_sound {prog : Prog} (hwf : prog.wf = true)
    (h : prog.reports = true) : ∃ path, prog.Returns path := by
  have hf := prog.wf_facts hwf
  obtain ⟨path, hv, hh, hr, hg⟩ :=
    pairGo_sound hf true prog.fuel [] { ref := prog.retP, check := prog.retCheck, flag := false }
      prog.retS prog.ret
      ⟨hf.retLt, hf.retU.1, hf.retS, hf.retCoh, hf.retU.2, fun h => by simp at h⟩ h
  exact ⟨path, hv, hh, hr, hg⟩

end Molint.Memory
