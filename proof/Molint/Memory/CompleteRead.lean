import Molint.Memory.CompleteWalk
import Molint.Memory.CompleteDefs

/-!
# What a load reads in a run is a store the walks find

A run to `c` reads a load of a followed variable as the last store before the load's latest
execution (`Prog.evalP`, `Prog.evalS`, Run.lean). This file shows that the store is one the
rule's walk finds:

* `Prog.load_value_u`, `Prog.load_value_s`: the load that a pair is read at, judged whole
  (`storesReaching`, internal/flow/store.go:25);
* `Prog.load_value_edge_u`, `Prog.load_value_edge_s`: the load that a φ-node's block `blk`
  dominates, read along the `k`-th edge of `blk` of the run's latest visit of `blk`
  (`storesOnEdge`, `pairStoresOnEdge`, internal/flow/pair.go:136).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The latest visit of the load's block -/

/-- Two blocks that dominate each other, one of them reached by a walk, are one block. -/
theorem Prog.rd_dom_antisymm {prog : Prog} {a b : Nat} (hab : prog.Dom a b) (hba : prog.Dom b a) :
    ∀ (n : Nat) {ns : List Nat}, ns.length ≤ n → prog.Walk b ns → a = b := by
  intro n
  induction n with
  | zero =>
    intro ns hlen hw
    obtain ⟨ns', rfl⟩ := hw.head
    simp at hlen
  | succ n ih =>
    intro ns hlen hw
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨X, Y, hXY, -⟩ := list_first (hab ns hw)
    have hbY : b ∈ Y := by
      rcases List.mem_cons.mp (hba _ (hw.prefix_walk X a Y hXY)) with h | h
      · exact absurd h.symm hne
      · exact h
    obtain ⟨Y1, Y2, hY, -⟩ := list_first hbY
    have hns : ns = (X ++ a :: Y1) ++ b :: Y2 := by rw [hXY, hY]; simp
    have hwb := hw.prefix_walk (X ++ a :: Y1) b Y2 hns
    refine hne (ih ?_ hwb)
    rw [hns] at hlen
    simp only [List.length_append, List.length_cons] at hlen ⊢
    omega

/-- A run to a block that `b` dominates is a run up to its latest visit of `b` (or the entry,
when `b` is the entry and the run never comes back to it), then visits to other blocks. -/
theorem Prog.rd_split {prog : Prog} {path : List Visit} (hv : Valid prog path) {b : Nat}
    (hdom : prog.Dom b (here path)) :
    ∃ ext path0, path = ext ++ path0 ∧ (∀ w ∈ ext, w.blk ≠ b) ∧ here path0 = b := by
  have hb := hdom _ (Prog.valid_walk hv)
  by_cases hm : b ∈ path.map Visit.blk
  · obtain ⟨Rpost, kw, Rpre, rfl, hpost⟩ := split_visit hm
    exact ⟨Rpost, ⟨b, kw⟩ :: Rpre, rfl, hpost, rfl⟩
  · have h0 : b = 0 := by
      simp only [Prog.blocksOf, List.mem_append, List.mem_singleton] at hb
      rcases hb with h | h
      · exact absurd h hm
      · exact h
    refine ⟨path, [], by simp, fun w hw hwb => hm (List.mem_map.mpr ⟨w, hw, hwb⟩), ?_⟩
    rw [h0]
    rfl

/-- **The latest visit of the load's block is in `ext`, or is the visit of `blk`.** The run is
`ext ++ ⟨blk, k⟩ :: rest`, `ext` never visits `blk`, `blk` dominates `b`, and `b` dominates the
run's end. When `b ≠ blk`, `b` does not dominate `blk`, so a run that did not visit `b` in `ext`
could reach its end without `b`. -/
theorem Prog.rd_split_edge (prog : Prog) (hf : prog.WfFacts) {blk k b : Nat}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) (hb : b < prog.n)
    (hdomB : prog.Dom b (here (ext ++ ⟨blk, k⟩ :: rest))) (hdomBlk : prog.Dom blk b) :
    ∃ ext1 ext2, ext = ext1 ++ ext2 ∧ (∀ w ∈ ext1, w.blk ≠ b) ∧
      here (ext2 ++ ⟨blk, k⟩ :: rest) = b := by
  by_cases hbb : b = blk
  · subst hbb
    exact ⟨ext, [], by simp, hne, rfl⟩
  · have hm : b ∈ ext.map Visit.blk := by
      refine Classical.byContradiction fun hm => ?_
      have hnd : ¬ prog.Dom b blk := fun hd => by
        obtain ⟨ns, hw⟩ := hf.reach b hb
        exact hbb (prog.rd_dom_antisymm hdomBlk hd _ (Nat.le_refl _) hw).symm
      simp only [Prog.Dom, Classical.not_forall] at hnd
      obtain ⟨ns, hw, hbn⟩ := hnd
      obtain ⟨ns', rfl⟩ := hw.head
      have hwc := (Prog.valid_walk hv).replace (ext.map Visit.blk) blk
        (rest.map Visit.blk ++ [0]) ns' (by simp [Prog.blocksOf]) hw
      have := hdomB _ hwc
      simp only [List.mem_append, List.mem_cons] at this
      rcases this with h | h | h
      · exact hm h
      · exact hbb h
      · exact hbn (List.mem_cons_of_mem _ h)
    obtain ⟨Rpost, kw, Rpre, rfl, hpost⟩ := split_visit hm
    exact ⟨Rpost, ⟨b, kw⟩ :: Rpre, rfl, hpost, rfl⟩

/-- The edge a run took into its last visited block is that block's edge to the block the run
stood in before. -/
theorem Prog.rd_pred_edge {prog : Prog} {blk k : Nat} {rest : List Visit}
    (hv : Valid prog (⟨blk, k⟩ :: rest)) : (prog.preds blk)[k]? = some (here rest) := by
  cases hv with
  | cons _ hs =>
    obtain ⟨e, he, hp⟩ := hs
    simp only [Prog.preds, List.getElem?_map]
    rw [he, Option.map_some, hp]

/-- The trace of a run whose latest visit of `b` is the run `path0`: the latest execution of the
load at event `i` of `b`, and behind it what `path0` left behind that event. -/
theorem Prog.rd_trace_load (prog : Prog) (v : Var) {b i : Nat}
    (hl : (prog.events b)[i]? = some v.loadE) {ext path0 : List Visit}
    (hne : ∀ w ∈ ext, w.blk ≠ b) (hh : here path0 = b) :
    ∃ A, prog.trace (ext ++ path0) = A ++ v.loadT b i :: prog.tailOf path0 i ∧
      v.loadT b i ∉ A := by
  obtain ⟨X, hX, hX'⟩ := prog.trace_append_avoid ext path0 hne
  obtain ⟨A, hA, hA'⟩ := prog.trace_event (path := path0) (i := i) (e := v.loadE)
    (by rw [hh]; exact hl)
  refine ⟨X ++ A, ?_, ?_⟩
  · rw [hX, hA, Var.loadE_toT, hh]
    simp
  · have hXn : v.loadT b i ∉ X := Var.loadT_not_mem (Q := fun x _ => x ≠ b) hX' v (by simp)
    rw [hh] at hA'
    have hAn : v.loadT b i ∉ A := Var.loadT_not_mem (Q := fun x y => x = b ∧ i < y) hA' v (by simp)
    simp [hXn, hAn]

/-! ## The first store behind an event of a run -/

/-- **The first store a run leaves behind an event is one a path with no store reads.** -/
theorem Prog.rd_reads_of_find (prog : Prog) (v : Var) (path : List Visit) :
    Valid prog path → ∀ {e0 : Nat} {t0 : TEv},
      (prog.tailOf path e0).find? (TEv.stores v) = some t0 →
      ∃ d, prog.Reads v d (here path) e0 ∧ prog.evT d = some t0 := by
  induction path with
  | nil =>
    intro _ e0 t0 h
    have hf := prog.find_evBefore v 0 e0
    simp only [Prog.tailOf] at h
    rw [h] at hf
    cases hj : prog.lastStore v 0 e0 with
    | none => rw [hj] at hf; simp at hf
    | some j =>
      rw [hj] at hf
      exact ⟨⟨0, j⟩, .here hj, by simpa [Prog.evT] using hf.symm⟩
  | cons w rest ih =>
    intro hv e0 t0 h
    cases hv with
    | cons hv hs =>
    obtain ⟨e, he, hp⟩ := hs
    cases hj : prog.lastStore v w.blk e0 with
    | some j =>
      have hf := prog.find_tailOf_some (R := w :: rest) (v := v) (e0 := e0) (j := j) hj
      rw [h] at hf
      exact ⟨⟨w.blk, j⟩, .here hj, by simpa [Prog.evT, here] using hf.symm⟩
    | none =>
      rw [prog.find_tailOf_none w rest hj, ← Prog.tailOf_len] at h
      obtain ⟨d, hr, hd⟩ := ih hv h
      have hpred : here rest ∈ prog.preds w.blk := by
        rw [← hp]
        exact List.mem_map.mpr ⟨e, List.mem_of_getElem? he, rfl⟩
      exact ⟨d, .step hj hpred hr, hd⟩

/-- **As `Prog.rd_reads_of_find`, on a run that visits `blk` and then only other blocks.** The
first store is found before the path back reaches `blk`, or in `blk` itself; or the path reaches
`blk` with no store, and the store reaches the end of the block the run came to `blk` from. -/
theorem Prog.rd_readsE_of_find (prog : Prog) (v : Var) {blk k : Nat} {rest : List Visit}
    (ext : List Visit) :
    Valid prog (ext ++ ⟨blk, k⟩ :: rest) → (∀ w ∈ ext, w.blk ≠ blk) → ∀ {e0 : Nat} {t0 : TEv},
      (prog.tailOf (ext ++ ⟨blk, k⟩ :: rest) e0).find? (TEv.stores v) = some t0 →
      ∃ d, prog.evT d = some t0 ∧
        (prog.ReadsE v blk d (here (ext ++ ⟨blk, k⟩ :: rest)) e0 ∨
          (prog.EntryE v blk (here (ext ++ ⟨blk, k⟩ :: rest)) e0 ∧
            prog.Reads v d (here rest) (prog.len (here rest)))) := by
  induction ext with
  | nil =>
    intro hv _ e0 t0 h
    simp only [List.nil_append] at hv h ⊢
    cases hv with
    | cons hv _ =>
    cases hj : prog.lastStore v blk e0 with
    | some j =>
      have hf := prog.find_tailOf_some (R := ⟨blk, k⟩ :: rest) (v := v) (e0 := e0) (j := j) hj
      rw [h] at hf
      exact ⟨⟨blk, j⟩, by simpa [Prog.evT, here] using hf.symm, .inl (.here hj)⟩
    | none =>
      rw [prog.find_tailOf_none ⟨blk, k⟩ rest hj, ← Prog.tailOf_len] at h
      obtain ⟨d, hr, hd⟩ := prog.rd_reads_of_find v rest hv h
      exact ⟨d, hd, .inr ⟨.here hj rfl, hr⟩⟩
  | cons w ext ih =>
    intro hv hne e0 t0 h
    have hw : w.blk ≠ blk := hne w (List.mem_cons_self ..)
    simp only [List.cons_append] at hv h ⊢
    cases hv with
    | cons hv hs =>
    obtain ⟨e, he, hp⟩ := hs
    cases hj : prog.lastStore v w.blk e0 with
    | some j =>
      have hf := prog.find_tailOf_some (R := w :: (ext ++ ⟨blk, k⟩ :: rest)) (v := v) (e0 := e0)
        (j := j) hj
      rw [h] at hf
      exact ⟨⟨w.blk, j⟩, by simpa [Prog.evT, here] using hf.symm, .inl (.here hj)⟩
    | none =>
      rw [prog.find_tailOf_none w _ hj, ← Prog.tailOf_len] at h
      obtain ⟨d, hd, hr⟩ := ih hv (fun x hx => hne x (List.mem_cons_of_mem _ hx)) h
      have hpred : here (ext ++ ⟨blk, k⟩ :: rest) ∈ prog.preds w.blk := by
        rw [← hp]
        exact List.mem_map.mpr ⟨e, List.mem_of_getElem? he, rfl⟩
      rcases hr with hr | ⟨hE, hr⟩
      · exact ⟨d, hd, .inl (.step hj hw hpred hr)⟩
      · exact ⟨d, hd, .inr ⟨.step hj hw hpred hE, hr⟩⟩

/-! ## Where the load stands in the trace, and the store the walks list -/

/-- **The latest execution of a load, and the store it reads, which `storesReaching` lists.** -/
theorem Prog.rd_locate (prog : Prog) (hf : prog.WfFacts) (v : Var) {path : List Visit}
    (hv : Valid prog path) {b i : Nat} (hl : (prog.events b)[i]? = some v.loadE)
    (hdom : prog.Dom b (here path)) :
    ∃ A T, prog.trace path = A ++ v.loadT b i :: T ∧ v.loadT b i ∉ A ∧
      ∀ t0, T.find? (TEv.stores v) = some t0 →
        ∃ d, d ∈ prog.storesReaching v ⟨b, i⟩ ∧ prog.evT d = some t0 := by
  obtain ⟨ext, path0, rfl, hne, hh⟩ := prog.rd_split hv hdom
  obtain ⟨A, htr, hA⟩ := prog.rd_trace_load v hl hne hh
  refine ⟨A, _, htr, hA, fun t0 ht0 => ?_⟩
  obtain ⟨d, hr, hd⟩ := prog.rd_reads_of_find v path0 (Prog.valid_suffix ext hv) ht0
  rw [hh] at hr
  exact ⟨d, prog.storesBefore_complete v hf.predLt (prog.events_lt hl) hr, hd⟩

/-- **As `Prog.rd_locate`, for the load read along edge `k` of `blk`**: the store is one
`storesOnEdge` lists. -/
theorem Prog.rd_locate_edge (prog : Prog) (hf : prog.WfFacts) (v : Var) {blk k : Nat}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) {b i : Nat} (hl : (prog.events b)[i]? = some v.loadE)
    (hdomB : prog.Dom b (here (ext ++ ⟨blk, k⟩ :: rest))) (hdomBlk : prog.Dom blk b) :
    ∃ A T, prog.trace (ext ++ ⟨blk, k⟩ :: rest) = A ++ v.loadT b i :: T ∧ v.loadT b i ∉ A ∧
      ∀ t0, T.find? (TEv.stores v) = some t0 →
        ∃ d, d ∈ prog.storesOnEdge v ⟨b, i⟩ blk k ∧ prog.evT d = some t0 := by
  have hb : b < prog.n := prog.events_lt hl
  obtain ⟨ext1, ext2, rfl, hne1, hh⟩ := prog.rd_split_edge hf hv hne hb hdomB hdomBlk
  rw [List.append_assoc] at hv ⊢
  have hv0 : Valid prog (ext2 ++ ⟨blk, k⟩ :: rest) := Prog.valid_suffix ext1 hv
  have hne2 : ∀ w ∈ ext2, w.blk ≠ blk := fun w hw => hne w (List.mem_append_right _ hw)
  have hq := Prog.rd_pred_edge (Prog.valid_suffix ext2 hv0)
  obtain ⟨A, htr, hA⟩ := prog.rd_trace_load v hl hne1 hh
  refine ⟨A, _, htr, hA, fun t0 ht0 => ?_⟩
  obtain ⟨d, hd, hr | ⟨hE, hr⟩⟩ := prog.rd_readsE_of_find v ext2 hv0 hne2 ht0
  · rw [hh] at hr
    exact ⟨d, prog.storesOnEdge_complete_reads v hf.predLt hb hr, hd⟩
  · rw [hh] at hE
    exact ⟨d, prog.storesOnEdge_complete_entry v hf.predLt hb hq hE hr, hd⟩

/-! ## The value a load reads -/

/-- A trace with no store of the pointer leaves it with no value. -/
theorem Prog.rd_memU_none (prog : Prog) :
    ∀ (T : List TEv), T.find? (TEv.stores .u) = none → prog.memU T = none
  | [], _ => rfl
  | t :: T, h => by
    have ih := Prog.rd_memU_none prog T
    cases t <;> simp_all [TEv.stores, Prog.memU]

/-- A trace with no store of the second result leaves it with no value. -/
theorem Prog.rd_memS_none (prog : Prog) :
    ∀ (T : List TEv), T.find? (TEv.stores .s) = none → prog.memS T = none
  | [], _ => rfl
  | t :: T, h => by
    have ih := Prog.rd_memS_none prog T
    cases t <;> simp_all [TEv.stores, Prog.memS]

/-- **A load of the pointer has the value of the store it reads.** In a trace whose latest
execution of the load has `T` behind it, the load reads the first store in `T`, which is a
constant. -/
theorem Prog.rd_finish_u (prog : Prog) (hf : prog.WfFacts) (hfu : prog.fu = true)
    {Q : Pos → Prop} {b i : Nat} {A T : List TEv} (hA : TEv.loadU b i ∉ A)
    (hQ : ∀ t0, T.find? (TEv.stores .u) = some t0 → ∃ d, Q d ∧ prog.evT d = some t0)
    (hc : ∀ t ∈ A ++ TEv.loadU b i :: T, t.constOk = true) {v : PV}
    (h : prog.evalP (A ++ TEv.loadU b i :: T) (.load b i) = some v) :
    ∃ d, Q d ∧ ∃ op chk, prog.storedU d = some (op, chk) ∧ op.isConst = true ∧
      op.constVal.bind chk.apply = some v := by
  rw [Prog.evalP_load_skip prog b i A _ (fun x hx hx' => hA (hx' ▸ hx))] at h
  simp only [Prog.evalP, and_self, ite_true, hfu] at h
  have hcT : ∀ t ∈ T, t.constOk = true := fun t ht => hc t (by simp [ht])
  cases hfind : T.find? (TEv.stores .u) with
  | none => rw [prog.rd_memU_none T hfind] at h; cases h
  | some t0 =>
    obtain ⟨d, hd, hev⟩ := hQ t0 hfind
    rw [prog.memU_of_find T hcT hfind] at h
    have hs : t0.stores .u = true := List.find?_some hfind
    unfold Prog.evT at hev
    cases hed : (prog.events d.blk)[d.idx]? with
    | none => rw [hed] at hev; cases hev
    | some ev =>
      rw [hed, Option.map_some, Option.some.injEq] at hev
      subst hev
      rw [Event.toT_stores] at hs
      cases hi : ev.intoU with
      | none => simp [Event.stores, hi] at hs
      | some oc =>
        obtain ⟨op, chk⟩ := oc
        have hst : prog.storedU d = some (op, chk) := by
          simp [Prog.storedU, Prog.eventAt, hed, hi]
        refine ⟨d, hd, op, chk, hst, (prog.storedU_const hf hst).1, ?_⟩
        rw [← Event.valU_toT hi d.blk d.idx]
        exact h

/-- **A load of the second result has the value of the store it reads.** -/
theorem Prog.rd_finish_s (prog : Prog) (hf : prog.WfFacts) (hfs : prog.fs = true)
    {Q : Pos → Prop} {b i : Nat} {A T : List TEv} (hA : TEv.loadS b i ∉ A)
    (hQ : ∀ t0, T.find? (TEv.stores .s) = some t0 → ∃ d, Q d ∧ prog.evT d = some t0)
    (hc : ∀ t ∈ A ++ TEv.loadS b i :: T, t.constOk = true) {w : SV}
    (h : prog.evalS (A ++ TEv.loadS b i :: T) (.load b i) = some w) :
    ∃ d, Q d ∧ ∃ sop, prog.storedS d = some sop ∧ sop.isConst = true ∧
      sop.constVal = some w := by
  rw [Prog.evalS_load_skip prog b i A _ (fun x hx hx' => hA (hx' ▸ hx))] at h
  simp only [Prog.evalS, and_self, ite_true, hfs] at h
  have hcT : ∀ t ∈ T, t.constOk = true := fun t ht => hc t (by simp [ht])
  cases hfind : T.find? (TEv.stores .s) with
  | none => rw [prog.rd_memS_none T hfind] at h; cases h
  | some t0 =>
    obtain ⟨d, hd, hev⟩ := hQ t0 hfind
    rw [prog.memS_of_find T hcT hfind] at h
    have hs : t0.stores .s = true := List.find?_some hfind
    unfold Prog.evT at hev
    cases hed : (prog.events d.blk)[d.idx]? with
    | none => rw [hed] at hev; cases hev
    | some ev =>
      rw [hed, Option.map_some, Option.some.injEq] at hev
      subst hev
      rw [Event.toT_stores] at hs
      cases hi : ev.intoS with
      | none => simp [Event.stores, hi] at hs
      | some sop =>
        have hst : prog.storedS d = some sop := by
          simp [Prog.storedS, Prog.eventAt, hed, hi]
        refine ⟨d, hd, sop, hst, prog.storedS_const hf hst, ?_⟩
        rw [← Event.valS_toT hi d.blk d.idx]
        exact h

/-! ## The four statements -/

/-- **A load of the pointer, read by a run, reads a store that `storesReaching` lists**, and the
value it reads is the value that store brings. -/
theorem Prog.load_value_u (prog : Prog) (hf : prog.WfFacts) {path : List Visit}
    (hv : Valid prog path) {b i : Nat} (hl : (prog.events b)[i]? = some .loadU)
    (hdom : prog.Dom b (here path)) (hfu : prog.fu = true) {v : PV}
    (h : prog.evalP (prog.trace path) (.load b i) = some v) :
    ∃ d ∈ prog.storesReaching .u ⟨b, i⟩, ∃ op chk, prog.storedU d = some (op, chk) ∧
      op.isConst = true ∧ op.constVal.bind chk.apply = some v := by
  obtain ⟨A, T, htr, hA, hT⟩ := prog.rd_locate hf .u hv hl hdom
  have hc := prog.trace_constOk hf.consts path
  rw [htr] at hc h
  exact prog.rd_finish_u hf hfu hA hT hc h

theorem Prog.load_value_s (prog : Prog) (hf : prog.WfFacts) {path : List Visit}
    (hv : Valid prog path) {b i : Nat} (hl : (prog.events b)[i]? = some .loadS)
    (hdom : prog.Dom b (here path)) (hfs : prog.fs = true) {w : SV}
    (h : prog.evalS (prog.trace path) (.load b i) = some w) :
    ∃ d ∈ prog.storesReaching .s ⟨b, i⟩, ∃ sop, prog.storedS d = some sop ∧
      sop.isConst = true ∧ sop.constVal = some w := by
  obtain ⟨A, T, htr, hA, hT⟩ := prog.rd_locate hf .s hv hl hdom
  have hc := prog.trace_constOk hf.consts path
  rw [htr] at hc h
  exact prog.rd_finish_s hf hfs hA hT hc h

/-- **The load is read along the edge of the run's latest visit of `blk`.** The run is
`ext ++ ⟨blk, k⟩ :: rest`, and `ext` never visits `blk`. The load's block dominates the run's end
and is dominated by `blk`, so the run's latest execution of the load is after its latest visit of
`blk` (or in it). The store it reads is one `storesOnEdge` lists along edge `k`. -/
theorem Prog.load_value_edge_u (prog : Prog) (hf : prog.WfFacts) {blk k : Nat}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) {b i : Nat} (hl : (prog.events b)[i]? = some .loadU)
    (hdomB : prog.Dom b (here (ext ++ ⟨blk, k⟩ :: rest))) (hdomBlk : prog.Dom blk b)
    (hfu : prog.fu = true) {v : PV}
    (h : prog.evalP (prog.trace (ext ++ ⟨blk, k⟩ :: rest)) (.load b i) = some v) :
    ∃ d ∈ prog.storesOnEdge .u ⟨b, i⟩ blk k, ∃ op chk, prog.storedU d = some (op, chk) ∧
      op.isConst = true ∧ op.constVal.bind chk.apply = some v := by
  obtain ⟨A, T, htr, hA, hT⟩ := prog.rd_locate_edge hf .u hv hne hl hdomB hdomBlk
  have hc := prog.trace_constOk hf.consts (ext ++ ⟨blk, k⟩ :: rest)
  rw [htr] at hc h
  exact prog.rd_finish_u hf hfu hA hT hc h

theorem Prog.load_value_edge_s (prog : Prog) (hf : prog.WfFacts) {blk k : Nat}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) {b i : Nat} (hl : (prog.events b)[i]? = some .loadS)
    (hdomB : prog.Dom b (here (ext ++ ⟨blk, k⟩ :: rest))) (hdomBlk : prog.Dom blk b)
    (hfs : prog.fs = true) {w : SV}
    (h : prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: rest)) (.load b i) = some w) :
    ∃ d ∈ prog.storesOnEdge .s ⟨b, i⟩ blk k, ∃ sop, prog.storedS d = some sop ∧
      sop.isConst = true ∧ sop.constVal = some w := by
  obtain ⟨A, T, htr, hA, hT⟩ := prog.rd_locate_edge hf .s hv hne hl hdomB hdomBlk
  have hc := prog.trace_constOk hf.consts (ext ++ ⟨blk, k⟩ :: rest)
  rw [htr] at hc h
  exact prog.rd_finish_s hf hfs hA hT hc h

end Molint.Memory
