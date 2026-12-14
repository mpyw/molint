import Molint.Memory.SoundBase
import Molint.Memory.LoadStep
import Molint.Memory.TwoLoad

/-!
# Soundness of the memory rule

`Prog.reports_sound`: on a program that passes `Prog.wf`, a report means that some
run returns a nil pointer that the rule reports, with the bad constant beside it.

The proof follows the rule's recursion (`pairGo`). A pair read at block `c` is
reported only when the pairs it is taken apart into are, and each step is turned
into a run: the φ-node of `blk` read along edge `k` is the operand of the edge,
read where the edge comes from, and the run goes on through `blk` to `c` without
visiting `blk` again; a load read along an edge is the stores that reach it, and
`LoadStep.lean` builds the run for those; two loads are `TwoLoad.lean`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The loops of the rule -/

theorem firstTrue_true {α : Type} {step : List Key → α → Bool × List Key} {l : List α} :
    ∀ ks, (firstTrue step l ks).1 = true → ∃ x ∈ l, ∃ s, (step s x).1 = true := by
  induction l with
  | nil => intro ks h; simp [firstTrue] at h
  | cons x xs ih =>
    intro ks h
    simp only [firstTrue] at h
    by_cases hx : (step ks x).1 = true
    · exact ⟨x, List.mem_cons_self .., ks, hx⟩
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨y, hy, s, hs⟩ := ih _ h
      exact ⟨y, List.mem_cons_of_mem _ hy, s, hs⟩

theorem edgeLoop_true {rec : List Key → Alt → SRef → Bool × List Key} {prog : Prog} {blk : Nat}
    {p : Alt} {g : SRef} {ks : List Nat} {seen : List Key}
    (h : (edgeLoop rec prog blk p g ks seen).1 = true) :
    ∃ k ∈ ks, ∃ pa ∈ prog.stepP blk k p, ∃ ga ∈ prog.stepS blk k g, ∃ s, (rec s pa ga).1 = true := by
  unfold edgeLoop at h
  obtain ⟨k, hk, s1, h1⟩ := firstTrue_true _ h
  obtain ⟨pa, hpa, s2, h2⟩ := firstTrue_true _ h1
  obtain ⟨ga, hga, s3, h3⟩ := firstTrue_true _ h2
  exact ⟨k, hk, pa, hpa, ga, hga, s3, h3⟩

/-! ## Which block the rule takes -/

theorem blockOf_some {p : Alt} {g : SRef} {blk : Nat} (h : blockOf p g = some blk) :
    g = .phi blk ∨ ((∀ z, g ≠ .phi z) ∧ p.ref = .phi blk) := by
  unfold blockOf at h
  cases g with
  | phi z => simp at h; exact .inl (by rw [h])
  | bad | good | out | load b i =>
    all_goals
      right
      refine ⟨by simp, ?_⟩
      rcases hr : p.ref with _ | _ | _ | z | ⟨b', i'⟩ <;> simp [hr] at h
      rw [h]

theorem blockOf_cases {p : Alt} {g : SRef} {blk : Nat} (h : blockOf p g = some blk)
    (hc : p.ref.coh g = true) :
    (p.ref = .phi blk ∨ ∀ z, p.ref ≠ .phi z) ∧ (g = .phi blk ∨ ∀ z, g ≠ .phi z) ∧
      (p.ref = .phi blk ∨ g = .phi blk) := by
  rcases blockOf_some h with hg | ⟨hgn, hp⟩
  · subst hg
    refine ⟨?_, .inl rfl, .inr rfl⟩
    cases hr : p.ref with
    | phi z =>
      rw [hr] at hc
      simp [PRef.coh] at hc
      subst hc
      exact .inl rfl
    | _ => exact .inr (by simp)
  · exact ⟨.inl hp, .inr hgn, .inl hp⟩

theorem Prog.pairBlock_coh (prog : Prog) {later : Bool} {p : Alt} {g : SRef}
    (h : p.ref.coh g = true) : prog.pairBlock later p g = blockOf p g := by
  unfold Prog.pairBlock
  rcases hr : p.ref with _ | _ | _ | w | ⟨b, i⟩ <;> cases g <;> simp_all [PRef.coh, blockOf]

theorem Prog.pairBlock_none (prog : Prog) {later : Bool} {p : Alt} {g : SRef} :
    prog.pairBlock later p g = none ↔ blockOf p g = none := by
  unfold Prog.pairBlock blockOf
  rcases hr : p.ref with _ | _ | _ | w | ⟨b, i⟩ <;> cases g <;> simp <;> split <;> simp

theorem Prog.pairBlock_some (prog : Prog) {later : Bool} {p : Alt} {g : SRef} {blk : Nat}
    (h : prog.pairBlock later p g = some blk) : g = .phi blk ∨ p.ref = .phi blk := by
  unfold Prog.pairBlock blockOf at h
  rcases hr : p.ref with _ | _ | _ | w | ⟨b, i⟩ <;> cases g <;> simp [hr] at h <;>
    (try split at h) <;> simp_all

theorem blockOf_none {p : Alt} {g : SRef} (h : blockOf p g = none) :
    (∀ z, g ≠ .phi z) ∧ (∀ z, p.ref ≠ .phi z) := by
  unfold blockOf at h
  cases g with
  | phi z => simp at h
  | bad | good | out | load b i =>
    all_goals
      refine ⟨by simp, ?_⟩
      rcases hr : p.ref with _ | _ | _ | z | ⟨b', i'⟩ <;> simp [hr] at h <;> simp


/-! ## What a store brings -/

theorem Prog.storedU_facts {prog : Prog} (hf : prog.WfFacts) {d : Pos} {op : PRef} {chk : Check}
    (h : prog.storedU d = some (op, chk)) : op.isConst = true ∧ op.deadFree chk = true := by
  unfold Prog.storedU Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h
    have hc := hf.consts d.blk d.idx ev hev
    cases ev with
    | allocU =>
      simp [Event.intoU] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, rfl⟩
    | storeU op' chk' =>
      simp only [Event.intoU, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa [Event.toT, TEv.constOk] using hc, hf.storeDead d.blk d.idx _ _ hev⟩
    | _ => simp [Event.intoU] at h

theorem Prog.storedS_isConst {prog : Prog} (hf : prog.WfFacts) {d : Pos} {op : SRef}
    (h : prog.storedS d = some op) : op.isConst = true := by
  unfold Prog.storedS Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h
    have hc := hf.consts d.blk d.idx ev hev
    cases ev with
    | allocS z =>
      cases z <;> simp [Event.intoS] at h <;> subst h <;> rfl
    | storeS op' =>
      simp only [Event.intoS, Option.some.injEq] at h
      subst h
      simpa [Event.toT, TEv.constOk] using hc
    | _ => simp [Event.intoS] at h

/-! ## The shape of a step -/

theorem Prog.stepP_phi {prog : Prog} {blk k : Nat} {p : Alt} {e : Edge} (hp : p.ref = .phi blk)
    (hek : (prog.edges blk)[k]? = some e) :
    prog.stepP blk k p = [{ ref := e.uop, check := e.ucheck, flag := p.flag }] := by
  simp [Prog.stepP, hp, hek]

theorem Prog.stepP_const {prog : Prog} {blk k : Nat} {p : Alt} (hp : p.ref.isConst = true) :
    prog.stepP blk k p = [p] := by
  unfold Prog.stepP
  cases hr : p.ref <;> simp_all [PRef.isConst]

theorem Prog.stepP_keep {prog : Prog} {blk k b i : Nat} {p : Alt} (hp : p.ref = .load b i)
    (h : ¬ (prog.fu = true ∧ prog.dominates blk b = true)) : prog.stepP blk k p = [p] := by
  unfold Prog.stepP
  simp only [hp]
  simp [h]

theorem Prog.stepS_phi {prog : Prog} {blk k : Nat} {g : SRef} {e : Edge} (hg : g = .phi blk)
    (hek : (prog.edges blk)[k]? = some e) : prog.stepS blk k g = [e.sop] := by
  subst hg
  simp [Prog.stepS, hek]

theorem Prog.stepS_const {prog : Prog} {blk k : Nat} {g : SRef} (hg : g.isConst = true) :
    prog.stepS blk k g = [g] := by
  unfold Prog.stepS
  cases g <;> simp_all [SRef.isConst]

theorem Prog.stepS_keep {prog : Prog} {blk k b i : Nat} (h : ¬ (prog.fs = true ∧ prog.dominates blk b = true)) :
    prog.stepS blk k (.load b i) = [.load b i] := by
  unfold Prog.stepS
  simp [h]

theorem Prog.dom_pred {prog : Prog} {b blk : Nat} {e : Edge} (hd : prog.Dom b blk) (hne : b ≠ blk)
    (he : e ∈ prog.edges blk) : prog.Dom b e.pred := by
  intro ns hw
  have := hd _ (Prog.Walk.step hw ⟨e, he, rfl⟩)
  simp only [List.mem_cons] at this
  rcases this with h | h
  · exact absurd h hne
  · exact h


theorem PRef.coh_left {r : PRef} (s : SRef) (h : ∀ z, r ≠ .phi z) : r.coh s = true := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => rfl

theorem PRef.coh_right (r : PRef) {s : SRef} (h : ∀ z, s ≠ .phi z) : r.coh s = true := by
  cases s with
  | phi z => exact absurd rfl (h z)
  | _ => cases r <;> rfl

theorem PRef.deadFree_absent (r : PRef) : r.deadFree .absent = true := by
  cases r <;> rfl

theorem PRef.placed_const {prog : Prog} {c : Nat} {r : PRef} (h : r.isConst = true) :
    r.Placed prog c := by
  cases r <;> simp_all [PRef.isConst, PRef.Placed]

theorem SRef.placed_const {prog : Prog} {c : Nat} {r : SRef} (h : r.isConst = true) :
    r.Placed prog c := by
  cases r <;> simp_all [SRef.isConst, SRef.Placed]

theorem Prog.mem_of_edge {prog : Prog} (hf : prog.WfFacts) {blk k : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) : e ∈ prog.edges blk ∧ e.pred < prog.n :=
  ⟨List.mem_of_getElem? hek, hf.predLt blk e.pred (List.mem_map.mpr ⟨e, List.mem_of_getElem? hek, rfl⟩)⟩

/-- Two blocks that dominate `c` are on a chain: where `blk` does not dominate `b`,
`b` dominates `blk`, and is another block. -/
theorem Prog.dom_chain_of {prog : Prog} (hf : prog.WfFacts) {c blk b : Nat} (hc : c < prog.n)
    (hblk : prog.Dom blk c) (hb : prog.Dom b c) (h : prog.dominates blk b = false) :
    prog.Dom b blk ∧ b ≠ blk := by
  obtain ⟨ns, hw⟩ := hf.reach c hc
  have hnd : ¬ prog.Dom blk b := fun hd => by
    have := (prog.dominates_iff hf.pos blk b).mpr hd
    simp [this] at h
  refine ⟨?_, ?_⟩
  · rcases Prog.Dom.chain hblk hb hw with hd | hd
    · exact absurd hd hnd
    · exact hd
  · rintro rfl
    exact hnd (fun ns hw => by obtain ⟨ns', rfl⟩ := hw.head; simp)

/-- What `Inv` keeps true of the pair along an edge of the block the rule takes. -/
theorem inv_step {prog : Prog} (hf : prog.WfFacts) {c blk k : Nat} {p : Alt} {g : SRef} {e : Edge}
    (hpos : Inv prog c p g) (hb : blockOf p g = some blk) (hek : (prog.edges blk)[k]? = some e)
    (hfu : ∀ b i, p.ref = .load b i → prog.fu = true) (hfs : ∀ b i, g = .load b i → prog.fs = true)
    {pa : Alt} (hpa : pa ∈ prog.stepP blk k p) {ga : SRef} (hga : ga ∈ prog.stepS blk k g) :
    Inv prog e.pred pa ga := by
  obtain ⟨he, hlt⟩ := Prog.mem_of_edge hf hek
  obtain ⟨hp, hg, hone⟩ := blockOf_cases hb hpos.coh
  -- the block of the φ-node dominates c
  have hdomBlk : prog.Dom blk c := by
    rcases hone with h | h
    · have := hpos.placedP; rw [h] at this; exact this.2
    · have := hpos.placedS; rw [h] at this; exact this.2
  rcases hp with hp | hpn
  · -- the pointer is the φ-node of blk
    have hU : prog.hasU blk = true := by have := hpos.placedP; rw [hp] at this; exact this.1
    obtain ⟨hpl, hdd, hnl⟩ := hf.edgeU blk hU e he
    rw [prog.stepP_phi hp hek] at hpa
    simp only [List.mem_singleton] at hpa
    subst hpa
    rcases hg with hg | hgn
    · have hS : prog.hasS blk = true := by have := hpos.placedS; rw [hg] at this; exact this.1
      rw [prog.stepS_phi hg hek] at hga
      simp only [List.mem_singleton] at hga
      subst hga
      exact ⟨hlt, hpl, (hf.edgeS blk hS e he).1, hf.edgeCoh blk hU hS e he, hdd, fun _ => hnl⟩
    · -- the second result is no φ-node: a constant, or a load
      have hga' : SRef.Placed prog e.pred ga ∧ ∀ z, ga ≠ .phi z := by
        cases g with
        | phi z => exact absurd rfl (hgn z)
        | bad | good | out =>
          rw [prog.stepS_const rfl] at hga
          simp only [List.mem_singleton] at hga
          subst hga
          exact ⟨SRef.placed_const rfl, by simp⟩
        | load b i =>
          by_cases hcond : prog.fs = true ∧ prog.dominates blk b = true
          · simp only [Prog.stepS, hcond.1, hcond.2, Bool.and_self, ite_true, List.mem_filterMap] at hga
            obtain ⟨d, -, hd⟩ := hga
            have hc := prog.storedS_isConst hf hd
            exact ⟨SRef.placed_const hc, by cases ga <;> simp_all [SRef.isConst]⟩
          · rw [prog.stepS_keep hcond] at hga
            simp only [List.mem_singleton] at hga
            subst hga
            have hs := hfs b i rfl
            have hd : prog.dominates blk b = false := by
              cases hh : prog.dominates blk b
              · rfl
              · exact absurd ⟨hs, hh⟩ hcond
            obtain ⟨hdb, hne⟩ := prog.dom_chain_of hf hpos.lt hdomBlk hpos.placedS.2 hd
            exact ⟨⟨hpos.placedS.1, prog.dom_pred hdb hne he⟩, by simp⟩
      exact ⟨hlt, hpl, hga'.1, PRef.coh_right _ hga'.2, hdd, fun _ => hnl⟩
  · -- the pointer is no φ-node, so the second result is the φ-node of blk
    have hg' : g = .phi blk := by
      rcases hone with h | h
      · exact absurd h (hpn blk)
      · exact h
    subst hg'
    have hS : prog.hasS blk = true := by have := hpos.placedS; simp only [SRef.Placed] at this; exact this.1
    rw [prog.stepS_phi rfl hek] at hga
    simp only [List.mem_singleton] at hga
    subst hga
    have hpa' : PRef.Placed prog e.pred pa.ref ∧ (∀ z, pa.ref ≠ .phi z) ∧
        pa.ref.deadFree pa.check = true ∧ (pa.flag = true → pa.ref.isLoad = false) := by
      cases hr : p.ref with
      | phi z => exact absurd hr (hpn z)
      | nilC | lit | out =>
        rw [prog.stepP_const (by rw [hr]; rfl)] at hpa
        simp only [List.mem_singleton] at hpa
        subst hpa
        refine ⟨PRef.placed_const (by rw [hr]; rfl), by rw [hr]; simp, hpos.dead, hpos.flag⟩
      | load b i =>
        by_cases hcond : prog.fu = true ∧ prog.dominates blk b = true
        · simp only [Prog.stepP, hr, hcond.1, hcond.2, Bool.and_self, ite_true, List.mem_filterMap] at hpa
          obtain ⟨d, -, hd⟩ := hpa
          cases hsd : prog.storedU d with
          | none => simp [hsd] at hd
          | some oc =>
            obtain ⟨op, chk⟩ := oc
            simp only [hsd, Option.map_some, Option.some.injEq] at hd
            subst hd
            obtain ⟨hc, hdd⟩ := prog.storedU_facts hf hsd
            refine ⟨PRef.placed_const hc, by cases op <;> simp_all [PRef.isConst], hdd, ?_⟩
            intro _
            cases op <;> simp_all [PRef.isConst, PRef.isLoad]
        · rw [prog.stepP_keep hr hcond] at hpa
          simp only [List.mem_singleton] at hpa
          subst hpa
          have hu := hfu b i hr
          have hd : prog.dominates blk b = false := by
            cases hh : prog.dominates blk b
            · rfl
            · exact absurd ⟨hu, hh⟩ hcond
          have hpP := hpos.placedP
          rw [hr] at hpP
          obtain ⟨hdb, hne⟩ := prog.dom_chain_of hf hpos.lt hdomBlk hpP.2 hd
          refine ⟨?_, by rw [hr]; simp, hpos.dead, hpos.flag⟩
          rw [hr]
          exact ⟨hpP.1, prog.dom_pred hdb hne he⟩
    exact ⟨hlt, hpa'.1, (hf.edgeS blk hS e he).1, PRef.coh_left _ hpa'.2.1, hpa'.2.2.1, hpa'.2.2.2⟩

end Molint.Memory
