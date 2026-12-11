import Molint.Memory.LoadStepFree

/-!
# A run for a step that reads a load along an edge

`Prog.stepP` and `Prog.stepS` read a load of `v` at event `i` of `b`, which the
block `blk` of a φ-node dominates, as the stores that reach it along edge `k`
of `blk` (`Prog.storesOnEdge`). Given a run `Rq` that ends in the edge's
predecessor, `Prog.onEdge_run` builds a run that ends in `c`, visits `blk`
along edge `k` last among the visits of `blk`, and reads the load as the store.

Before that visit it is `Rq`, or, when the walk from the load reached `blk`
with no store, a run `Rq'` that ends in the same block with the store last
(`Prog.reroute`). The other value of the pair is a constant or a φ-node of a
block `w` that dominates the predecessor, and `Rq'` keeps its value: it is `Rq`
up to the latest visit of `w`, and then avoids `w` (`Prog.SameFrom`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Two runs that agree on a φ-node -/

/-- The traces of `R` and `R'` end the same way, and neither enters `w` after that. A φ-node
of `w` has one value in both. -/
def Prog.SameFrom (prog : Prog) (w : Nat) (R R' : List Visit) : Prop :=
  ∃ X1 X2 T0, prog.trace R = X1 ++ T0 ∧ prog.trace R' = X2 ++ T0 ∧
    (∀ t ∈ X1, ∀ k, t ≠ TEv.enter w k) ∧ (∀ t ∈ X2, ∀ k, t ≠ TEv.enter w k)

/-- A run agrees with itself. -/
theorem Prog.sameFrom_refl (prog : Prog) (w : Nat) (R : List Visit) : prog.SameFrom w R R :=
  ⟨[], [], prog.trace R, rfl, rfl, by simp, by simp⟩

/-- Two runs that go on from one run without `w` agree on `w`. -/
theorem Prog.sameFrom_of (prog : Prog) {w : Nat} {A B T : List Visit}
    (hA : ∀ x ∈ A, x.blk ≠ w) (hB : ∀ x ∈ B, x.blk ≠ w) : prog.SameFrom w (A ++ T) (B ++ T) := by
  obtain ⟨X1, h1, h1'⟩ := prog.trace_append_noEnter A T hA
  obtain ⟨X2, h2, h2'⟩ := prog.trace_append_noEnter B T hB
  exact ⟨X1, X2, prog.trace T, h1, h2, h1', h2'⟩

/-- Two runs that agree on `w` give its φ-node of the pointer one value. -/
theorem Prog.SameFrom.evalP {prog : Prog} {w : Nat} {R R' : List Visit} (h : prog.SameFrom w R R') :
    prog.evalP (prog.trace R') (.phi w) = prog.evalP (prog.trace R) (.phi w) := by
  obtain ⟨X1, X2, T0, h1, h2, h1', h2'⟩ := h
  rw [h1, h2, prog.evalP_phi_skip X1 T0 h1', prog.evalP_phi_skip X2 T0 h2']

/-- Two runs that agree on `w` give its φ-node of the second result one value. -/
theorem Prog.SameFrom.evalS {prog : Prog} {w : Nat} {R R' : List Visit} (h : prog.SameFrom w R R') :
    prog.evalS (prog.trace R') (.phi w) = prog.evalS (prog.trace R) (.phi w) := by
  obtain ⟨X1, X2, T0, h1, h2, h1', h2'⟩ := h
  rw [h1, h2, prog.evalS_phi_skip X1 T0 h1', prog.evalS_phi_skip X2 T0 h2']

/-- The block of the φ-node a value is, if it is one. -/
def PRef.phiBlk : PRef → Option Nat
  | .phi z => some z
  | _ => none

/-- The block of the φ-node a second result is, if it is one. -/
def SRef.phiBlk : SRef → Option Nat
  | .phi z => some z
  | _ => none

/-- An operand that is no load has one value in two runs that agree on its φ-node. -/
theorem PRef.eval_keep (prog : Prog) {r : PRef} (hr : r.isLoad = false) {R R' : List Visit}
    (h : ∀ w, r.phiBlk = some w → prog.SameFrom w R R') :
    prog.evalP (prog.trace R') r = prog.evalP (prog.trace R) r := by
  cases r with
  | phi w => exact (h w rfl).evalP
  | load => simp [PRef.isLoad] at hr
  | _ => simp [Prog.evalP]

/-- As `PRef.eval_keep`, for the second result. -/
theorem SRef.eval_keep (prog : Prog) {r : SRef} (hr : r.isLoad = false) {R R' : List Visit}
    (h : ∀ w, r.phiBlk = some w → prog.SameFrom w R R') :
    prog.evalS (prog.trace R') r = prog.evalS (prog.trace R) r := by
  cases r with
  | phi w => exact (h w rfl).evalS
  | load => simp [SRef.isLoad] at hr
  | _ => simp [Prog.evalS]

/-! ## Blocks that store nothing -/

/-- A block other than the entry with no store stores nothing into either variable: the
`Alloc`s are in the entry block. -/
theorem Prog.lastStore_none_of (prog : Prog) (hf : prog.WfFacts) {x : Nat} (hx0 : x ≠ 0)
    (hs : prog.hasStore x = false) (v : Var) (end_ : Nat) : prog.lastStore v x end_ = none := by
  unfold Prog.lastStore
  rw [List.find?_eq_none]
  intro j _
  rw [Prog.stores_eq]
  cases hj : (prog.events x)[j]? with
  | none => simp
  | some ev =>
    obtain ⟨hu, hz⟩ := hf.noAlloc x j ev hj hx0
    have hst : ev.isStore = false := by
      simp only [Prog.hasStore, List.any_eq_false] at hs
      simpa using hs ev (List.mem_of_getElem? hj)
    cases ev with
    | allocU => exact absurd rfl hu
    | allocS z => exact absurd rfl (hz z)
    | storeU => simp [Event.isStore] at hst
    | storeS => simp [Event.isStore] at hst
    | loadU => cases v <;> simp [Event.stores, Event.intoU, Event.intoS]
    | loadS => cases v <;> simp [Event.stores, Event.intoU, Event.intoS]

/-- The first store in the trace of a run whose visits store nothing is the entry block's. -/
theorem Prog.find_trace_noStore (prog : Prog) (v : Var) :
    ∀ (R : List Visit), (∀ x ∈ R, prog.lastStore v x.blk (prog.len x.blk) = none) →
      (prog.trace R).find? (TEv.stores v) = (prog.trace []).find? (TEv.stores v)
  | [], _ => rfl
  | x :: R, h => by
    have ih := Prog.find_trace_noStore prog v R (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := prog.find_evBefore_none (h x (List.mem_cons_self ..))
    rw [Prog.evBefore_len] at hx
    simp [Prog.trace_cons, List.find?_append, hx, TEv.stores, ih]

/-- A φ-node of a block is chained when an edge of a block with that variable takes it. -/
theorem Prog.mem_chainedPhis_u {prog : Prog} {blk w : Nat} {e : Edge} (hU : prog.hasU blk = true)
    (he : e ∈ prog.edges blk) (hw : e.uop = .phi w) : w ∈ prog.chainedPhis := by
  unfold Prog.hasU at hU
  unfold Prog.edges at he
  cases hb : prog.blocks[blk]? with
  | none => simp [hb] at hU
  | some B =>
    simp only [hb] at hU he
    simp only [Prog.chainedPhis, List.mem_flatMap, List.mem_append]
    exact ⟨B, List.mem_of_getElem? hb, .inl ⟨e, he, by simp [hU, hw, PRef.phiBlock]⟩⟩

/-- As `Prog.mem_chainedPhis_u`, for the second result. -/
theorem Prog.mem_chainedPhis_s {prog : Prog} {blk w : Nat} {e : Edge} (hS : prog.hasS blk = true)
    (he : e ∈ prog.edges blk) (hw : e.sop = .phi w) : w ∈ prog.chainedPhis := by
  unfold Prog.hasS at hS
  unfold Prog.edges at he
  cases hb : prog.blocks[blk]? with
  | none => simp [hb] at hS
  | some B =>
    simp only [hb] at hS he
    simp only [Prog.chainedPhis, List.mem_flatMap, List.mem_append]
    exact ⟨B, List.mem_of_getElem? hb, .inl ⟨e, he, by simp [hS, hw, SRef.phiBlock]⟩⟩

/-! ## Rerouting a run to the store -/

/-- The latest visit of a block a run visits. -/
theorem split_visit {w : Nat} : ∀ {R : List Visit}, w ∈ R.map Visit.blk →
    ∃ Rpost kw Rpre, R = Rpost ++ ⟨w, kw⟩ :: Rpre ∧ ∀ x ∈ Rpost, x.blk ≠ w
  | [], h => by simp at h
  | x :: R, h => by
    by_cases hx : x.blk = w
    · refine ⟨[], x.k, R, ?_, by simp⟩
      cases x
      simp only at hx
      simp [hx]
    · have hR : w ∈ R.map Visit.blk := by
        simp only [List.map_cons, List.mem_cons] at h
        rcases h with h | h
        · exact absurd h.symm hx
        · exact h
      obtain ⟨Rpost, kw, Rpre, rfl, hpost⟩ := split_visit hR
      refine ⟨x :: Rpost, kw, Rpre, rfl, ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hpost y hy

/-- A block with an event is a block of the graph. -/
theorem Prog.lastStore_lt {prog : Prog} {v : Var} {b e0 j : Nat} (h : prog.lastStore v b e0 = some j) :
    b < prog.n := by
  obtain ⟨ev, hev⟩ := prog.lastStore_event v h
  exact prog.events_lt hev

/-- **A run to the end of `q` whose last store is `d`, that agrees with `Rq` on `w`.**
`d` reaches the end of `q` on a path with no store. When the other value of the pair is a
φ-node of a block `w` that dominates `q`, the new run is `Rq` up to its latest visit of `w`,
and then avoids `w`: `w` is chained (`WfFacts.chain`), so no block but the entry and `w`
that stores reaches it. -/
theorem Prog.reroute (prog : Prog) (hf : prog.WfFacts) (v : Var) {q : Nat} {d : Pos} (hq : q < prog.n)
    (hd : prog.Reads v d q (prog.len q)) {Rq : List Visit} (hRq : Valid prog Rq) (hh : here Rq = q)
    (W : Option Nat) (hW : ∀ w, W = some w → prog.Dom w q ∧ w ∈ prog.chainedPhis ∧ w ≠ 0) :
    ∃ Rq', Valid prog Rq' ∧ here Rq' = q ∧
      (prog.trace Rq').find? (TEv.stores v) =
        ((prog.events d.blk)[d.idx]?).map (fun ev => ev.toT d.blk d.idx) ∧
      ∀ w, W = some w → prog.SameFrom w Rq Rq' := by
  cases W with
  | none =>
    obtain ⟨R, hv, hhR, hf'⟩ := prog.reads_run v hf.predLt hf.reach hd hq
    have hlen := Prog.tailOf_len prog R
    rw [hhR] at hlen
    rw [hlen] at hf'
    exact ⟨R, hv, hhR, hf', fun _ h => by simp at h⟩
  | some w =>
    obtain ⟨hdw, hwc, hw0⟩ := hW w rfl
    have hwR : w ∈ Rq.map Visit.blk := by
      have hm := hdw _ (Prog.valid_walk hRq |> fun h => by rw [hh] at h; exact h)
      simp only [Prog.blocksOf, List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hm
      · exact absurd hm hw0
    obtain ⟨Rpost, kw, Rpre, rfl, hpost⟩ := split_visit hwR
    have hvw : Valid prog (⟨w, kw⟩ :: Rpre) := Prog.valid_suffix Rpost hRq
    have hhw : here (⟨w, kw⟩ :: Rpre) = w := rfl
    obtain ⟨hlD, hfrD⟩ := prog.reads_free_len hd
    have hDn : d.blk < prog.n := Prog.lastStore_lt hlD
    -- the new run: `ext` after the latest visit of `w`, avoiding `w`
    suffices hext : ∃ ext : List Visit, Valid prog (ext ++ ⟨w, kw⟩ :: Rpre) ∧
        here (ext ++ ⟨w, kw⟩ :: Rpre) = q ∧ (∀ x ∈ ext, x.blk ≠ w) ∧
        (prog.trace (ext ++ ⟨w, kw⟩ :: Rpre)).find? (TEv.stores v) =
          ((prog.events d.blk)[d.idx]?).map (fun ev => ev.toT d.blk d.idx) by
      obtain ⟨ext, hv, hhq, hav, hfind⟩ := hext
      refine ⟨ext ++ ⟨w, kw⟩ :: Rpre, hv, hhq, hfind, fun w' hw' => ?_⟩
      cases hw'
      exact prog.sameFrom_of hpost hav
    by_cases hD0 : d.blk = 0
    · -- the store is in the entry block: the path passes `w`, and goes on from its latest pass
      rcases prog.free_split (w := w) hfrD rfl with hfr | ⟨hlw, hfr⟩
      · exfalso
        obtain ⟨ext, hv, hhq, hav, -⟩ := prog.free_run hfr (R0 := []) .nil (by rw [hD0]; rfl)
        have hwk := Prog.valid_walk hv
        rw [hhq, Prog.blocksOf_append] at hwk
        have hm := hdw _ hwk
        simp only [Prog.blocksOf, List.map_nil, List.nil_append, List.mem_append,
          List.mem_map, List.mem_singleton] at hm
        rcases hm with ⟨x, hx, rfl⟩ | hm
        · exact (hav x hx).2 rfl
        · exact hw0 hm
      · obtain ⟨ext, hv, hhq, hav, hfind⟩ := prog.free_run hfr hvw hhw
        refine ⟨ext, hv, hhq, fun x hx => (hav x hx).2, ?_⟩
        have hlen := Prog.tailOf_len prog (ext ++ ⟨w, kw⟩ :: Rpre)
        rw [hhq] at hlen
        rw [← hlen, hfind, prog.find_tailOf_none ⟨w, kw⟩ Rpre hlw]
        -- every block before the latest visit of `w` reaches `w`, so stores nothing
        have hpre : ∀ x ∈ Rpre, prog.lastStore v x.blk (prog.len x.blk) = none := by
          intro x hx
          by_cases hxw : x.blk = w
          · rw [hxw]; exact hlw
          · have hx0 := Prog.valid_ne_entry hf.entryEdges hvw x (List.mem_cons_of_mem _ hx)
            have hxr := Prog.valid_reach hvw x (List.mem_cons_of_mem _ hx)
            have hxn := Prog.valid_lt hvw x (List.mem_cons_of_mem _ hx)
            have hs : prog.hasStore x.blk = false := by
              refine Bool.eq_false_iff.mpr fun hs => ?_
              exact hf.chain w hwc x.blk hxn hs hx0 hxw hxr
            exact prog.lastStore_none_of hf hx0 hs v _
        rw [prog.find_trace_noStore v Rpre hpre]
        have hl0 : prog.lastStore v (here []) (prog.len 0) = some d.idx := by
          simp only [here]
          rw [← hD0]
          exact hlD
        have h0 := prog.find_tailOf_some hl0
        have ht0 : prog.trace [] = prog.tailOf [] (prog.len 0) := (Prog.tailOf_len prog []).symm
        rw [ht0, h0]
        simp only [here]
        rw [hD0]
    · -- the store is in another block, which `w` dominates; the path from it avoids `w`
      have hfr : prog.Free v (fun x => True ∧ x ≠ w) d.blk (prog.len d.blk) q (prog.len q) := by
        by_cases hDw : d.blk = w
        · have := prog.free_avoid_src hlD hfrD rfl
          rw [hDw] at this ⊢
          exact this
        · obtain ⟨ev, hev, hst⟩ := prog.reads_event v hd
          obtain ⟨hu, hz⟩ := hf.noAlloc d.blk d.idx ev hev hD0
          have hs : prog.hasStore d.blk = true := by
            simp only [Prog.hasStore, List.any_eq_true]
            refine ⟨ev, List.mem_of_getElem? hev, ?_⟩
            cases ev with
            | allocU => exact absurd rfl hu
            | allocS z => exact absurd rfl (hz z)
            | storeU => rfl
            | storeS => rfl
            | loadU => cases v <;> simp [Event.stores, Event.intoU, Event.intoS] at hst
            | loadS => cases v <;> simp [Event.stores, Event.intoU, Event.intoS] at hst
          exact prog.free_avoid_unreach (hf.chain w hwc d.blk hDn hs hD0 hDw) hfrD
      have hdD : prog.Dom w d.blk := Prog.free_dom hfr (fun _ h => h.2) hdw
      obtain ⟨ns, hns⟩ := hf.reach d.blk hDn
      obtain ⟨ext1, hv1, hh1, hav1⟩ := Prog.extend_avoid hdD hns hvw hhw
      obtain ⟨ext2, hv2, hh2, hav2, hfind⟩ := prog.free_run hfr hv1 hh1
      refine ⟨ext2 ++ ext1, by simpa using hv2, by simpa using hh2, ?_, ?_⟩
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact (hav2 x hx).2
        · exact hav1 x hx
      · have hlen := Prog.tailOf_len prog (ext2 ++ ext1 ++ ⟨w, kw⟩ :: Rpre)
        rw [List.append_assoc] at hlen
        rw [hh2] at hlen
        rw [List.append_assoc, ← hlen, hfind]
        have hl1 : prog.lastStore v (here (ext1 ++ ⟨w, kw⟩ :: Rpre)) (prog.len d.blk) = some d.idx := by
          rw [hh1]
          exact hlD
        rw [prog.find_tailOf_some hl1, hh1]

/-! ## From the visit of `blk` to the load, and on to `c` -/

/-- **The walk from the load finds the store.** After `Rq` and the visit of `blk` along edge
`k`, the run goes to the store's block without `blk`, which dominates it, then along the path
with no store to the load. -/
theorem Prog.out_run (prog : Prog) (hf : prog.WfFacts) {v : Var} {blk k b i D e0 j : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) (hdom : prog.Dom blk b)
    (hl : prog.lastStore v D e0 = some j) (hfr : prog.Free v (· ≠ blk) D e0 b i)
    {Rq : List Visit} (hRq : Valid prog Rq) (hh : here Rq = e.pred) :
    ∃ E, Valid prog (E ++ ⟨blk, k⟩ :: Rq) ∧ here (E ++ ⟨blk, k⟩ :: Rq) = b ∧ (∀ x ∈ E, x.blk ≠ blk) ∧
      (prog.tailOf (E ++ ⟨blk, k⟩ :: Rq) i).find? (TEv.stores v) =
        ((prog.events D)[j]?).map fun ev => ev.toT D j := by
  have hv1 : Valid prog (⟨blk, k⟩ :: Rq) := .cons hRq ⟨e, hek, hh.symm⟩
  have hdD : prog.Dom blk D := Prog.free_dom hfr (fun _ h => h) hdom
  obtain ⟨ns, hns⟩ := hf.reach D (Prog.lastStore_lt hl)
  obtain ⟨ext1, hv2, hh2, hav1⟩ := Prog.extend_avoid hdD hns hv1 rfl
  obtain ⟨ext2, hv3, hh3, hav2, hfind⟩ := prog.free_run hfr hv2 hh2
  refine ⟨ext2 ++ ext1, by simpa using hv3, by simpa using hh3, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hav2 x hx
    · exact hav1 x hx
  · have hl1 : prog.lastStore v (here (ext1 ++ ⟨blk, k⟩ :: Rq)) e0 = some j := by
      rw [hh2]
      exact hl
    rw [List.append_assoc, hfind, prog.find_tailOf_some hl1, hh2]

/-- **The walk from the load reaches `blk` with no store.** After `Rq` and the visit of `blk`
along edge `k`, the run follows the path with no store to the load, which reads what `Rq`
left. -/
theorem Prog.entry_run (prog : Prog) {v : Var} {blk k b i e0 : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e)
    (hl : prog.lastStore v blk e0 = none) (hfr : prog.Free v (· ≠ blk) blk e0 b i)
    {Rq : List Visit} (hRq : Valid prog Rq) (hh : here Rq = e.pred) :
    ∃ E, Valid prog (E ++ ⟨blk, k⟩ :: Rq) ∧ here (E ++ ⟨blk, k⟩ :: Rq) = b ∧ (∀ x ∈ E, x.blk ≠ blk) ∧
      (prog.tailOf (E ++ ⟨blk, k⟩ :: Rq) i).find? (TEv.stores v) =
        (prog.trace Rq).find? (TEv.stores v) := by
  have hv1 : Valid prog (⟨blk, k⟩ :: Rq) := .cons hRq ⟨e, hek, hh.symm⟩
  obtain ⟨ext, hv2, hh2, hav, hfind⟩ := prog.free_run hfr hv1 rfl
  exact ⟨ext, hv2, hh2, hav, by rw [hfind]; exact prog.find_tailOf_none ⟨blk, k⟩ Rq hl⟩

/-- **On from the load to `c`.** A run that stands in the load's block goes on to `c` without
the load's block or `blk`, so that the load and the φ-node of `blk` keep their values: the
latest execution of the load is the one the run just made. -/
theorem Prog.finish_run (prog : Prog) (hf : prog.WfFacts) {blk k b i c : Nat} {ev : Event}
    (hdom : prog.Dom blk b) (hbc : prog.Dom b c) (hc : c < prog.n) (hev : (prog.events b)[i]? = some ev)
    {E0 Rq : List Visit} (hv : Valid prog (E0 ++ ⟨blk, k⟩ :: Rq)) (hh : here (E0 ++ ⟨blk, k⟩ :: Rq) = b)
    (hav : ∀ x ∈ E0, x.blk ≠ blk) :
    ∃ E, Valid prog (E ++ ⟨blk, k⟩ :: Rq) ∧ here (E ++ ⟨blk, k⟩ :: Rq) = c ∧ (∀ x ∈ E, x.blk ≠ blk) ∧
      ∃ A, prog.trace (E ++ ⟨blk, k⟩ :: Rq) = A ++ ev.toT b i :: prog.tailOf (E0 ++ ⟨blk, k⟩ :: Rq) i ∧
        ∀ t ∈ A, t ≠ TEv.loadU b i ∧ t ≠ TEv.loadS b i := by
  obtain ⟨ns, hns⟩ := hf.reach c hc
  have hext : ∃ ext : List Visit, Valid prog (ext ++ (E0 ++ ⟨blk, k⟩ :: Rq)) ∧
      here (ext ++ (E0 ++ ⟨blk, k⟩ :: Rq)) = c ∧ ∀ x ∈ ext, x.blk ≠ b ∧ x.blk ≠ blk := by
    by_cases hb : b = blk
    · obtain ⟨ext, h1, h2, h3⟩ := Prog.extend_avoid hbc hns hv hh
      exact ⟨ext, h1, h2, fun x hx => ⟨h3 x hx, hb ▸ h3 x hx⟩⟩
    · exact Prog.extend_avoid2 hdom hbc (Ne.symm hb) hns hv hh
  obtain ⟨ext, hv', hh', hav'⟩ := hext
  obtain ⟨X, hX, hX'⟩ := prog.trace_append_avoid (b := b) ext (E0 ++ ⟨blk, k⟩ :: Rq)
    (fun x hx => (hav' x hx).1)
  obtain ⟨A0, hA0, hA0'⟩ := prog.trace_event (path := E0 ++ ⟨blk, k⟩ :: Rq) (i := i) (by rw [hh]; exact hev)
  refine ⟨ext ++ E0, by simpa using hv', by simpa using hh', ?_, X ++ A0, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hav' x hx).2
    · exact hav x hx
  · rw [List.append_assoc, hX, hA0, hh]
    simp
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact ⟨fun h => (hX' t ht).1 b i h rfl, fun h => (hX' t ht).2 b i h rfl⟩
    · exact ⟨fun h => Nat.lt_irrefl _ ((hA0' t ht).1 b i h).2,
        fun h => Nat.lt_irrefl _ ((hA0' t ht).2 b i h).2⟩

/-- **A run for a step that reads a load along an edge.** `d` is a store that
`Prog.storesOnEdge` lists for the load at event `i` of `b`, which `blk` dominates, along edge
`k` of `blk`, and `Rq` a run that ends in the edge's predecessor. Some run ends in `c`, visits
`blk` along edge `k` last among its visits of `blk`, after a run `Rq'` that agrees with `Rq` on
the φ-node of `W`, and the latest execution of the load reads the store `d`. -/
theorem Prog.onEdge_run (prog : Prog) (hf : prog.WfFacts) (v : Var) {blk k b i c : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) (hdom : prog.Dom blk b) (hbc : prog.Dom b c)
    (hc : c < prog.n) {ev : Event} (hev : (prog.events b)[i]? = some ev)
    {d : Pos} (hd : d ∈ prog.storesOnEdge v ⟨b, i⟩ blk k)
    {Rq : List Visit} (hRq : Valid prog Rq) (hh : here Rq = e.pred)
    (W : Option Nat) (hW : ∀ w, W = some w → prog.Dom w e.pred ∧ w ∈ prog.chainedPhis ∧ w ≠ 0) :
    ∃ Rq' E, Valid prog (E ++ ⟨blk, k⟩ :: Rq') ∧ here (E ++ ⟨blk, k⟩ :: Rq') = c ∧
      (∀ x ∈ E, x.blk ≠ blk) ∧ (∀ w, W = some w → prog.SameFrom w Rq Rq') ∧
      ∃ A T, prog.trace (E ++ ⟨blk, k⟩ :: Rq') = A ++ ev.toT b i :: T ∧
        (∀ t ∈ A, t ≠ TEv.loadU b i ∧ t ≠ TEv.loadS b i) ∧
        T.find? (TEv.stores v) = ((prog.events d.blk)[d.idx]?).map fun ev' => ev'.toT d.blk d.idx := by
  rcases prog.storesOnEdge_spec hd with ⟨e0, hl, hfr⟩ | ⟨q, hq, hreads, e0, hl, hfr⟩
  · obtain ⟨E0, hv, hhb, hav, hfind⟩ := prog.out_run hf hek hdom hl hfr hRq hh
    obtain ⟨E, hv', hh', hav', A, hA, hA'⟩ := prog.finish_run hf hdom hbc hc hev hv hhb hav
    exact ⟨Rq, E, hv', hh', hav', fun w _ => prog.sameFrom_refl w Rq, A, _, hA, hA', hfind⟩
  · have hqe : q = e.pred := by
      simp only [Prog.preds, List.getElem?_map, hek, Option.map_some, Option.some.injEq] at hq
      exact hq.symm
    subst hqe
    have hqn : e.pred < prog.n :=
      hf.predLt blk e.pred (List.mem_map.mpr ⟨e, List.mem_of_getElem? hek, rfl⟩)
    obtain ⟨Rq', hv1, hh1, hf1, hsame⟩ := prog.reroute hf v hqn hreads hRq hh W hW
    obtain ⟨E0, hv, hhb, hav, hfind⟩ := prog.entry_run hek hl hfr hv1 hh1
    obtain ⟨E, hv', hh', hav', A, hA, hA'⟩ := prog.finish_run hf hdom hbc hc hev hv hhb hav
    exact ⟨Rq', E, hv', hh', hav', hsame, A, _, hA, hA', hfind.trans hf1⟩

end Molint.Memory
