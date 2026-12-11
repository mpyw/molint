import Molint.Memory.Sound
import Molint.Memory.LoadStep

/-!
# One step of the rule, as a run

A pair the rule reads at `c` is taken apart along an edge `k` of a block
`blk` that dominates `c`. A pair that holds where the edge comes from holds at `c`:
the run goes on through `blk`, and every value of the pair is read as the
step gave it. This file does the steps that need no walk of the graph; the steps
that read a load as the stores that reach it are `LoadStep.lean`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- **A run through an edge keeps the values the step names.** The pair `(pa, ga)` holds
where the edge `k` of `blk` comes from. If every value of `(p, g)` read after the visit of `blk`
is the value the step gave, whatever the run goes on through (but `blk`, and the block
`G` of a load that is read as it was), the pair holds at `c`. -/
theorem sat_lift {prog : Prog} (hf : prog.WfFacts) {c blk k : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) (hdom : prog.Dom blk c) (hc : c < prog.n)
    {G : Option Nat} (hG : ∀ b, G = some b → prog.Dom b blk ∧ b ≠ blk)
    {p pa : Alt} {g ga : SRef} (hq : Sat prog e.pred pa ga)
    (hck : p.check = .absent) (hfl : pa.flag = p.flag)
    (hP : ∀ (ext R : List Visit), (∀ w ∈ ext, w.blk ≠ blk) →
      (∀ b, G = some b → ∀ w ∈ ext, w.blk ≠ b) →
      prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: R)) p.ref =
        (prog.evalP (prog.trace R) pa.ref).bind pa.check.apply)
    (hS : ∀ (ext R : List Visit), (∀ w ∈ ext, w.blk ≠ blk) →
      (∀ b, G = some b → ∀ w ∈ ext, w.blk ≠ b) →
      prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: R)) g = prog.evalS (prog.trace R) ga) :
    Sat prog c p g := by
  obtain ⟨R, hv, hh, ⟨v, hv1, hv2⟩, hs⟩ := hq
  have hext : ∃ ext, Valid prog (ext ++ ⟨blk, k⟩ :: R) ∧ here (ext ++ ⟨blk, k⟩ :: R) = c ∧
      (∀ w ∈ ext, w.blk ≠ blk) ∧ (∀ b, G = some b → ∀ w ∈ ext, w.blk ≠ b) := by
    cases hG' : G with
    | none =>
      obtain ⟨ext, h1, h2, h3⟩ := Prog.extend_phi hf hek hdom hc hv hh
      exact ⟨ext, h1, h2, h3, by simp⟩
    | some b =>
      obtain ⟨hb, hne⟩ := hG b hG'
      obtain ⟨ext, h1, h2, h3⟩ := Prog.extend_phi2 hf hek hb hne hdom hc hv hh
      exact ⟨ext, h1, h2, fun w hw => (h3 w hw).1, by
        intro b' hb' w hw
        cases hb'
        exact (h3 w hw).2⟩
  obtain ⟨ext, h1, h2, h3, h4⟩ := hext
  refine ⟨ext ++ ⟨blk, k⟩ :: R, h1, h2, ⟨v, ?_, hv2⟩, ?_⟩
  · unfold Prog.evalAlt at hv1 ⊢
    rw [hP ext R h3 h4, hck]
    simp only [Option.bind_assoc, bind_absent] at hv1 ⊢
    rw [← hfl]
    exact hv1
  · rw [hS ext R h3 h4]
    exact hs

/-- A φ-node of the block, read after a visit of the block. -/
theorem evalP_lift_phi {prog : Prog} {blk k : Nat} {e : Edge} (hek : (prog.edges blk)[k]? = some e)
    (ext R : List Visit) (h : ∀ w ∈ ext, w.blk ≠ blk) :
    prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: R)) (.phi blk) =
      (prog.evalP (prog.trace R) e.uop).bind e.ucheck.apply := by
  rw [prog.evalP_ext_phi ext _ h, prog.evalP_visit_phi R hek]

theorem evalS_lift_phi {prog : Prog} {blk k : Nat} {e : Edge} (hek : (prog.edges blk)[k]? = some e)
    (ext R : List Visit) (h : ∀ w ∈ ext, w.blk ≠ blk) :
    prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: R)) (.phi blk) =
      prog.evalS (prog.trace R) e.sop := by
  rw [prog.evalS_ext_phi ext _ h, prog.evalS_visit_phi R hek]

/-- A load of a block the run does not visit again is what it was. -/
theorem evalP_lift_load {prog : Prog} {blk k b i : Nat} (hne : b ≠ blk) (ext R : List Visit)
    (h : ∀ w ∈ ext, w.blk ≠ b) :
    prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: R)) (.load b i) =
      prog.evalP (prog.trace R) (.load b i) := by
  have : ext ++ ⟨blk, k⟩ :: R = (ext ++ [⟨blk, k⟩]) ++ R := by simp
  rw [this]
  refine prog.evalP_ext_load _ _ ?_
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h w hw
  · simp only [List.mem_singleton] at hw
    subst hw
    exact fun h' => hne h'.symm

theorem evalS_lift_load {prog : Prog} {blk k b i : Nat} (hne : b ≠ blk) (ext R : List Visit)
    (h : ∀ w ∈ ext, w.blk ≠ b) :
    prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: R)) (.load b i) =
      prog.evalS (prog.trace R) (.load b i) := by
  have : ext ++ ⟨blk, k⟩ :: R = (ext ++ [⟨blk, k⟩]) ++ R := by simp
  rw [this]
  refine prog.evalS_ext_load _ _ ?_
  intro w hw
  rcases List.mem_append.mp hw with hw | hw
  · exact h w hw
  · simp only [List.mem_singleton] at hw
    subst hw
    exact fun h' => hne h'.symm


/-- The block the rule takes dominates the block the pair is read at. -/
theorem Inv.dom_blk {prog : Prog} {c blk : Nat} {p : Alt} {g : SRef} (hpos : Inv prog c p g)
    (hb : blockOf p g = some blk) : prog.Dom blk c := by
  rcases blockOf_some hb with hg | ⟨_, hp⟩
  · have := hpos.placedS; rw [hg] at this; exact this.2
  · have := hpos.placedP; rw [hp] at this; exact this.2

/-- A load that the step leaves as it is lies on a dominator of the block of the φ-node. -/
theorem kept_load_dom {prog : Prog} (hf : prog.WfFacts) {c blk b : Nat}
    (hdomBlk : prog.Dom blk c) (hlt : c < prog.n) (hb : prog.Dom b c)
    {fv : Bool} (hfv : fv = true) (hcond : ¬ (fv = true ∧ prog.dominates blk b = true)) :
    prog.Dom b blk ∧ b ≠ blk := by
  have hd : prog.dominates blk b = false := by
    cases hh : prog.dominates blk b
    · rfl
    · exact absurd ⟨hfv, hh⟩ hcond
  exact prog.dom_chain_of hf hlt hdomBlk hb hd

/-- **A step of the rule is a run.** The pair is read at `c`, where the check on the
pointer is settled, and the rule takes the edge `k` of `blk` and reads the pair `(pa, ga)` where
the edge comes from. A run that gives that pair gives this one. -/
theorem sat_of_step {prog : Prog} (hf : prog.WfFacts) {c blk k : Nat} {p : Alt} {g : SRef} {e : Edge}
    (hpos : Inv prog c p g) (hck : p.check = .absent) (hb : blockOf p g = some blk)
    (hek : (prog.edges blk)[k]? = some e)
    (hfu : ∀ b i, p.ref = .load b i → prog.fu = true) (hfs : ∀ b i, g = .load b i → prog.fs = true)
    {pa : Alt} (hpa : pa ∈ prog.stepP blk k p) {ga : SRef} (hga : ga ∈ prog.stepS blk k g)
    (hsat : Sat prog e.pred pa ga) : Sat prog c p g := by
  have hdomBlk := hpos.dom_blk hb
  have hlt := hpos.lt
  have hpa_c : ∀ {r : PRef}, p.ref = r → r.isConst = true → pa = p := by
    intro r hr hc
    rw [prog.stepP_const (by rw [hr]; exact hc)] at hpa
    simpa using hpa
  have hga_c : ∀ {r : SRef}, g = r → r.isConst = true → ga = g := by
    intro r hr hc
    rw [prog.stepS_const (by rw [hr]; exact hc)] at hga
    simpa using hga
  have hP_const : ∀ {r : PRef}, p.ref = r → r.isConst = true → pa = p →
      ∀ ext R : List Visit, prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: R)) p.ref =
        (prog.evalP (prog.trace R) pa.ref).bind pa.check.apply := by
    intro r hr hc hpa' ext R
    subst hpa'
    rw [hck]
    simp only [bind_absent]
    rw [hr, prog.evalP_const hc, prog.evalP_const hc]
  rcases blockOf_some hb with hg | ⟨hgn, hp⟩
  · -- the second result is the φ-node of the block
    subst hg
    rw [prog.stepS_phi rfl hek] at hga
    simp only [List.mem_singleton] at hga
    subst hga
    have hS : ∀ ext R : List Visit, (∀ w ∈ ext, w.blk ≠ blk) →
        prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: R)) (.phi blk) = prog.evalS (prog.trace R) e.sop :=
      fun ext R h => evalS_lift_phi hek ext R h
    cases hr : p.ref with
    | phi z =>
      have hz : z = blk := by
        have := hpos.coh
        rw [hr] at this
        simpa [PRef.coh] using this
      subst hz
      rw [prog.stepP_phi hr hek] at hpa
      simp only [List.mem_singleton] at hpa
      subst hpa
      refine sat_lift hf hek hdomBlk hlt (G := none) (by simp) hsat hck rfl ?_ (fun ext R h _ => hS ext R h)
      intro ext R h _
      rw [hr]
      exact evalP_lift_phi hek ext R h
    | nilC | lit | out =>
      all_goals
        have hpa' := hpa_c hr rfl
        subst hpa'
        exact sat_lift hf hek hdomBlk hlt (G := none) (by simp) hsat hck rfl
          (fun ext R _ _ => hP_const hr rfl rfl ext R) (fun ext R h _ => hS ext R h)
    | load b i =>
      have hu := hfu b i hr
      by_cases hcond : prog.fu = true ∧ prog.dominates blk b = true
      · exact sat_of_step_pload hf hpos hck rfl hr hu hcond.2 hek hpa hsat
      · rw [prog.stepP_keep hr hcond] at hpa
        simp only [List.mem_singleton] at hpa
        subst hpa
        have hpP := hpos.placedP
        rw [hr] at hpP
        obtain ⟨hdb, hne⟩ := kept_load_dom hf hdomBlk hlt hpP.2 hu hcond
        refine sat_lift hf hek hdomBlk hlt (G := some b) ?_ hsat hck rfl ?_
          (fun ext R h _ => hS ext R h)
        · intro b' hb'
          cases hb'
          exact ⟨hdb, hne⟩
        · intro ext R h hG
          rw [hr, hck]
          simp only [bind_absent]
          exact evalP_lift_load hne ext R (hG b rfl)
  · -- the pointer is the φ-node of the block
    have hU : prog.hasU blk = true := by have := hpos.placedP; rw [hp] at this; exact this.1
    rw [prog.stepP_phi hp hek] at hpa
    simp only [List.mem_singleton] at hpa
    subst hpa
    have hP : ∀ ext R : List Visit, (∀ w ∈ ext, w.blk ≠ blk) →
        prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: R)) p.ref =
          (prog.evalP (prog.trace R) e.uop).bind e.ucheck.apply := by
      intro ext R h
      rw [hp]
      exact evalP_lift_phi hek ext R h
    cases hgg : g with
    | phi z => exact absurd hgg (hgn z)
    | bad | good | out =>
      all_goals
        have hga' := hga_c hgg rfl
        exact sat_lift hf hek hdomBlk hlt (G := none) (by simp) hsat hck rfl
          (fun ext R h _ => hP ext R h) (fun ext R _ _ => by
            rw [hga', hgg]
            rw [prog.evalS_const rfl, prog.evalS_const rfl])
    | load b i =>
      have hs := hfs b i hgg
      by_cases hcond : prog.fs = true ∧ prog.dominates blk b = true
      · rw [hgg] at hga hpos
        exact sat_of_step_gload hf hpos hck hp hs hcond.2 hek hga hsat
      · rw [hgg] at hga hpos
        rw [prog.stepS_keep hcond] at hga
        simp only [List.mem_singleton] at hga
        subst hga
        have hpS := hpos.placedS
        obtain ⟨hdb, hne⟩ := kept_load_dom hf hdomBlk hlt hpS.2 hs hcond
        refine sat_lift hf hek hdomBlk hlt (G := some b) ?_ hsat hck rfl
          (fun ext R h _ => hP ext R h) ?_
        · intro b' hb'
          cases hb'
          exact ⟨hdb, hne⟩
        · intro ext R h hG
          exact evalS_lift_load hne ext R (hG b rfl)

end Molint.Memory
