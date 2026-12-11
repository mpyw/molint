import Molint.Memory.LoadStepRun

/-!
# A step of the rule that reads a load along an edge

`Prog.stepP` and `Prog.stepS` read a load of a followed variable that the block
of the φ-node dominates as the stores that reach it along one edge. These two
lemmas say that a pair that holds where the edge comes from holds where the pair is read.

`Prog.onEdge_run` (LoadStepRun.lean) builds the run, for either variable. This file reads the
two values off it: the φ-node is the edge's operand as the run before the edge has it, and the
load is the constant of the store.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## What a store brings -/

/-- A store of the second result brings a constant, and a load that reads it reads that
constant. -/
theorem Prog.stored_valS (prog : Prog) (hc : prog.ConstOps) {d : Pos} {ga : SRef}
    (h : prog.storedS d = some ga) :
    ga.isConst = true ∧ ∃ ev, (prog.events d.blk)[d.idx]? = some ev ∧
      (ev.toT d.blk d.idx).valS = ga.constVal := by
  unfold Prog.storedS Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h
    have hk := hc d.blk d.idx ev hev
    cases ev with
    | allocS z =>
      cases z <;> simp only [Event.intoS, Option.some.injEq] at h <;> subst h <;>
        exact ⟨rfl, _, rfl, rfl⟩
    | storeS op =>
      simp only [Event.intoS, Option.some.injEq] at h
      subst h
      exact ⟨by simpa [Event.toT, TEv.constOk] using hk, _, rfl, rfl⟩
    | _ => simp [Event.intoS] at h

/-- A store of the pointer brings a constant, and a load that reads it reads that constant
through the check at the store. -/
theorem Prog.stored_valU (prog : Prog) (hc : prog.ConstOps) {d : Pos} {op : PRef} {chk : Check}
    (h : prog.storedU d = some (op, chk)) :
    op.isConst = true ∧ ∃ ev, (prog.events d.blk)[d.idx]? = some ev ∧
      (ev.toT d.blk d.idx).valU = op.constVal.bind chk.apply := by
  unfold Prog.storedU Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h
    have hk := hc d.blk d.idx ev hev
    cases ev with
    | allocU =>
      simp only [Event.intoU, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, _, rfl, rfl⟩
    | storeU op' chk' =>
      simp only [Event.intoU, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa [Event.toT, TEv.constOk] using hk, _, rfl, rfl⟩
    | _ => simp [Event.intoU] at h

/-- The latest execution of a load of the pointer reads the first store behind it. -/
theorem Prog.evalP_load_at (prog : Prog) (hfu : prog.fu = true) {b i : Nat} {A T : List TEv}
    (hA : ∀ t ∈ A, t ≠ TEv.loadU b i ∧ t ≠ TEv.loadS b i) (hT : ∀ t ∈ T, t.constOk = true)
    {t0 : TEv} (hfind : T.find? (TEv.stores .u) = some t0) :
    prog.evalP (A ++ TEv.loadU b i :: T) (.load b i) = t0.valU := by
  rw [prog.evalP_load_skip b i A _ (fun t ht => (hA t ht).1)]
  simp only [Prog.evalP, and_self, ite_true, hfu]
  exact prog.memU_of_find T hT hfind

/-- The latest execution of a load of the second result reads the first store behind it. -/
theorem Prog.evalS_load_at (prog : Prog) (hfs : prog.fs = true) {b i : Nat} {A T : List TEv}
    (hA : ∀ t ∈ A, t ≠ TEv.loadU b i ∧ t ≠ TEv.loadS b i) (hT : ∀ t ∈ T, t.constOk = true)
    {t0 : TEv} (hfind : T.find? (TEv.stores .s) = some t0) :
    prog.evalS (A ++ TEv.loadS b i :: T) (.load b i) = t0.valS := by
  rw [prog.evalS_load_skip b i A _ (fun t ht => (hA t ht).2)]
  simp only [Prog.evalS, and_self, ite_true, hfs]
  exact prog.memS_of_find T hT hfind

/-- The other value of the pair is a constant or a φ-node of a chained block that dominates
the edge's predecessor, never the entry. -/
theorem Prog.phiBlk_u (prog : Prog) (hf : prog.WfFacts) {blk : Nat} {e : Edge}
    (hU : prog.hasU blk = true) (he : e ∈ prog.edges blk) :
    ∀ w, e.uop.phiBlk = some w → prog.Dom w e.pred ∧ w ∈ prog.chainedPhis ∧ w ≠ 0 := by
  intro w hw
  obtain ⟨hpl, -, -⟩ := hf.edgeU blk hU e he
  cases hu : e.uop with
  | phi z =>
    rw [hu] at hw hpl
    simp only [PRef.phiBlk, Option.some.injEq] at hw
    subst hw
    obtain ⟨hUz, hDz⟩ := hpl
    refine ⟨hDz, prog.mem_chainedPhis_u hU he hu, fun h0 => ?_⟩
    rw [h0, hf.entryU] at hUz
    exact Bool.false_ne_true hUz
  | _ => rw [hu] at hw; simp [PRef.phiBlk] at hw

/-- As `Prog.phiBlk_u`, for the second result. -/
theorem Prog.phiBlk_s (prog : Prog) (hf : prog.WfFacts) {blk : Nat} {e : Edge}
    (hS : prog.hasS blk = true) (he : e ∈ prog.edges blk) :
    ∀ w, e.sop.phiBlk = some w → prog.Dom w e.pred ∧ w ∈ prog.chainedPhis ∧ w ≠ 0 := by
  intro w hw
  obtain ⟨hpl, -⟩ := hf.edgeS blk hS e he
  cases hu : e.sop with
  | phi z =>
    rw [hu] at hw hpl
    simp only [SRef.phiBlk, Option.some.injEq] at hw
    subst hw
    obtain ⟨hSz, hDz⟩ := hpl
    refine ⟨hDz, prog.mem_chainedPhis_s hS he hu, fun h0 => ?_⟩
    rw [h0, hf.entryS] at hSz
    exact Bool.false_ne_true hSz
  | _ => rw [hu] at hw; simp [SRef.phiBlk] at hw

/-! ## The two steps -/

/-- The pointer is the φ-node of `blk`, the second result a load that `blk` dominates. -/
theorem sat_of_step_gload {prog : Prog} (hf : prog.WfFacts) {c blk k b i : Nat} {p : Alt} {e : Edge}
    (hpos : Inv prog c p (.load b i)) (hck : p.check = .absent) (hp : p.ref = .phi blk)
    (hfs : prog.fs = true) (hdom : prog.dominates blk b = true)
    (hek : (prog.edges blk)[k]? = some e) {ga : SRef} (hga : ga ∈ prog.stepS blk k (.load b i))
    (hsat : Sat prog e.pred { ref := e.uop, check := e.ucheck, flag := p.flag } ga) :
    Sat prog c p (.load b i) := by
  have hpP := hpos.placedP
  rw [hp] at hpP
  obtain ⟨hU, -⟩ := hpP
  obtain ⟨hlb, hbc⟩ := hpos.placedS
  have hdom' : prog.Dom blk b := (prog.dominates_iff hf.pos blk b).mp hdom
  have he : e ∈ prog.edges blk := List.mem_of_getElem? hek
  obtain ⟨-, -, hnl⟩ := hf.edgeU blk hU e he
  have hga' : ga ∈ (prog.storesOnEdge .s ⟨b, i⟩ blk k).filterMap prog.storedS := by
    simpa [Prog.stepS, hfs, hdom] using hga
  obtain ⟨d, hd, hdg⟩ := List.mem_filterMap.mp hga'
  obtain ⟨Rq, hvq, hhq, hrep, hbad⟩ := hsat
  obtain ⟨Rq', E, hv, hh, hav, hsame, A, T, htr, hA, hfind⟩ :=
    prog.onEdge_run hf .s hek hdom' hbc hpos.lt hlb hd hvq hhq _ (prog.phiBlk_u hf hU he)
  refine ⟨E ++ ⟨blk, k⟩ :: Rq', hv, hh, ?_, ?_⟩
  · -- the φ-node of `blk` is the operand of edge `k`, which `Rq'` gives as `Rq` does
    unfold Alt.Reported at hrep ⊢
    obtain ⟨pv, hpv, hrv⟩ := hrep
    refine ⟨pv, ?_, hrv⟩
    obtain ⟨X, hX, hX'⟩ := prog.trace_append_noEnter E (⟨blk, k⟩ :: Rq') hav
    simp only [Prog.evalAlt, hp, hck, bind_absent] at hpv ⊢
    rw [hX, prog.evalP_phi_skip X _ hX', prog.evalP_trace_phi]
    simp only [↓reduceIte, hek]
    rw [PRef.eval_keep prog hnl hsame]
    exact hpv
  · -- the load reads the store `d`, whose constant is `ga`
    obtain ⟨hgc, ev, hev, hval⟩ := prog.stored_valS hf.consts hdg
    have hT : ∀ t ∈ T, t.constOk = true := fun t ht =>
      prog.trace_constOk hf.consts _ t (by rw [htr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    rw [hev, Option.map_some] at hfind
    rw [htr]
    show prog.evalS (A ++ TEv.loadS b i :: T) (.load b i) = some .bad
    rw [prog.evalS_load_at hfs hA hT hfind, hval, ← prog.evalS_const hgc (prog.trace Rq)]
    exact hbad

/-- The second result is the φ-node of `blk`, the pointer a load that `blk` dominates. -/
theorem sat_of_step_pload {prog : Prog} (hf : prog.WfFacts) {c blk k b i : Nat} {p : Alt} {g : SRef}
    {e : Edge}
    (hpos : Inv prog c p g) (hck : p.check = .absent) (hg : g = .phi blk) (hpl : p.ref = .load b i)
    (hfu : prog.fu = true) (hdom : prog.dominates blk b = true)
    (hek : (prog.edges blk)[k]? = some e) {pa : Alt} (hpa : pa ∈ prog.stepP blk k p)
    (hsat : Sat prog e.pred pa e.sop) :
    Sat prog c p g := by
  subst hg
  obtain ⟨hS, -⟩ := hpos.placedS
  have hpP := hpos.placedP
  rw [hpl] at hpP
  obtain ⟨hlb, hbc⟩ := hpP
  have hdom' : prog.Dom blk b := (prog.dominates_iff hf.pos blk b).mp hdom
  have he : e ∈ prog.edges blk := List.mem_of_getElem? hek
  obtain ⟨-, hnl⟩ := hf.edgeS blk hS e he
  unfold Prog.stepP at hpa
  rw [hpl] at hpa
  simp only [hfu, hdom, Bool.and_self, ite_true, List.mem_filterMap] at hpa
  obtain ⟨d, hd, hdp⟩ := hpa
  cases hsd : prog.storedU d with
  | none => rw [hsd] at hdp; simp at hdp
  | some oc =>
    obtain ⟨op, chk⟩ := oc
    rw [hsd] at hdp
    simp only [Option.map_some, Option.some.injEq] at hdp
    subst hdp
    obtain ⟨Rq, hvq, hhq, hrep, hbad⟩ := hsat
    obtain ⟨Rq', E, hv, hh, hav, hsame, A, T, htr, hA, hfind⟩ :=
      prog.onEdge_run hf .u hek hdom' hbc hpos.lt hlb hd hvq hhq _ (prog.phiBlk_s hf hS he)
    refine ⟨E ++ ⟨blk, k⟩ :: Rq', hv, hh, ?_, ?_⟩
    · -- the load reads the store `d`, whose constant through its check is the pointer of `pa`
      obtain ⟨hoc, ev, hev, hval⟩ := prog.stored_valU hf.consts hsd
      have hT : ∀ t ∈ T, t.constOk = true := fun t ht =>
        prog.trace_constOk hf.consts _ t (by rw [htr]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
      rw [hev, Option.map_some] at hfind
      unfold Alt.Reported at hrep ⊢
      obtain ⟨pv, hpv, hrv⟩ := hrep
      refine ⟨pv, ?_, hrv⟩
      simp only [Prog.evalAlt, hpl, hck, bind_absent] at hpv ⊢
      rw [prog.evalP_const hoc] at hpv
      rw [htr]
      show (prog.evalP (A ++ TEv.loadU b i :: T) (.load b i)).bind _ = _
      rw [prog.evalP_load_at hfu hA hT hfind, hval]
      exact hpv
    · -- the φ-node of `blk` is the operand of edge `k`, which `Rq'` gives as `Rq` does
      obtain ⟨X, hX, hX'⟩ := prog.trace_append_noEnter E (⟨blk, k⟩ :: Rq') hav
      rw [hX, prog.evalS_phi_skip X _ hX', prog.evalS_trace_phi]
      simp only [↓reduceIte, hek]
      rw [SRef.eval_keep prog hnl hsame]
      exact hbad

end Molint.Memory
