import Molint.Memory.CompleteDefs

/-!
# Two loads in a run: the walk of `pairStores` follows the run back

A run to `c` that reads the pointer's load `pl` and the second result's load `gl` reads each as
the last store before the load's latest execution. Walk back from the load that the run executed
last, past the other one: the walk of `pairStoresFrom` (`Prog.Found`, TwoLoadWalk.lean) finds the
two stores the run reads. The load executed last is the one `pairLoadBefore` does not skip
(`Prog.PS`, CompleteDefs.lean), since a load that comes first on every path to the other is
executed first in the run's last visits, when both dominate the block the run ends in.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## What the walk still looks for, as the event a load reads -/

/-- The walk has found a store whose event is `t`, or it has found none, and the first store
into `v` in the trace `T` behind it is `t`. As `Prog.WantL`, but the store is known by its trace
event: a store leaves no position in the trace. -/
def fd_WantL (prog : Prog) (v : Var) (o : Option Pos) (T : List TEv) (t : TEv) : Prop :=
  (∃ d, o = some d ∧ prog.evT d = some t) ∨ (o = none ∧ T.find? (TEv.stores v) = some t)

/-- As `fd_WantL` for the earlier load's variable once the walk has passed the earlier load
`elT`. Before, the walk has found nothing, and the first store into `v` behind the load's
latest execution in `T` is `t`. -/
def fd_WantE (prog : Prog) (v : Var) (elT : TEv) (passed : Bool) (o : Option Pos) (T : List TEv)
    (t : TEv) : Prop :=
  (passed = true ∧ fd_WantL prog v o T t) ∨
    (passed = false ∧ o = none ∧
      ∃ B T', T = B ++ elT :: T' ∧ elT ∉ B ∧ T'.find? (TEv.stores v) = some t)

/-- A store the walk has found does not depend on the trace behind it. -/
theorem fd_wantL_some {prog : Prog} {v : Var} {x : Pos} {T : List TEv} {t : TEv} (T' : List TEv)
    (h : fd_WantL prog v (some x) T t) : fd_WantL prog v (some x) T' t := by
  rcases h with h | ⟨h, -⟩
  · exact .inl h
  · cases h

/-- An event that is no store into `v` leaves what the walk looks for as it was. -/
theorem fd_wantL_cons {prog : Prog} {v : Var} {o : Option Pos} {T : List TEv} {t u : TEv}
    (hu : u.stores v = false) (h : fd_WantL prog v o (u :: T) t) : fd_WantL prog v o T t := by
  rcases h with h | ⟨ho, hf⟩
  · exact .inl h
  · exact .inr ⟨ho, by simpa [List.find?_cons, hu] using hf⟩

/-- Before the walk has passed the earlier load, an event that is not that load leaves what
the walk looks for as it was. -/
theorem fd_reads_cons {v : Var} {elT u : TEv} {T : List TEv} {t : TEv} (hne : u ≠ elT)
    (h : ∃ B T', u :: T = B ++ elT :: T' ∧ elT ∉ B ∧ T'.find? (TEv.stores v) = some t) :
    ∃ B T', T = B ++ elT :: T' ∧ elT ∉ B ∧ T'.find? (TEv.stores v) = some t := by
  obtain ⟨B, T', hT, hB, hf⟩ := h
  cases B with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at hT
    exact absurd hT.1 hne
  | cons x B =>
    simp only [List.cons_append, List.cons.injEq] at hT
    obtain ⟨-, rfl⟩ := hT
    exact ⟨B, T', rfl, fun m => hB (List.mem_cons_of_mem _ m), hf⟩

/-- As `fd_wantL_cons`, for the earlier load's variable, and an event that is not that load. -/
theorem fd_wantE_cons {prog : Prog} {v : Var} {elT : TEv} {p : Bool} {o : Option Pos}
    {T : List TEv} {t u : TEv} (hu : u.stores v = false) (hne : u ≠ elT)
    (h : fd_WantE prog v elT p o (u :: T) t) : fd_WantE prog v elT p o T t := by
  rcases h with ⟨hp, h⟩ | ⟨hp, ho, h⟩
  · exact .inl ⟨hp, fd_wantL_cons hu h⟩
  · exact .inr ⟨hp, ho, fd_reads_cons hne h⟩

/-- One event `u`, at `q`, of the scan: when it is the first store, it is the store found. -/
theorem fd_wantL_step {prog : Prog} {v : Var} {o : Option Pos} {T : List TEv} {q : Pos}
    {t u : TEv} (hq : prog.evT q = some u) (h : fd_WantL prog v o (u :: T) t) :
    fd_WantL prog v (if o.isNone && u.stores v then some q else o) T t := by
  cases o with
  | some x =>
    simp only [Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false]
    exact fd_wantL_some _ h
  | none =>
    by_cases hs : u.stores v = true
    · simp only [Option.isNone_none, hs, Bool.and_self, ite_true]
      rcases h with ⟨d, hd, -⟩ | ⟨-, hf⟩
      · cases hd
      · simp only [List.find?_cons, hs, Option.some.injEq] at hf
        exact .inl ⟨q, rfl, by rw [hq, hf]⟩
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.and_false, Bool.false_eq_true, ite_false]
      exact fd_wantL_cons hs h

/-- As `fd_wantL_step`, where the store counts only once the walk has passed the earlier load. -/
theorem fd_wantE_step {prog : Prog} {v : Var} {elT : TEv} {p : Bool} {o : Option Pos}
    {T : List TEv} {q : Pos} {t u : TEv} (hq : prog.evT q = some u) (hne : u ≠ elT)
    (h : fd_WantE prog v elT p o (u :: T) t) :
    fd_WantE prog v elT p (if p && o.isNone && u.stores v then some q else o) T t := by
  cases p with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    rcases h with ⟨h, -⟩ | ⟨-, ho, h⟩
    · cases h
    · exact .inr ⟨rfl, ho, fd_reads_cons hne h⟩
  | true =>
    simp only [Bool.true_and]
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl ⟨rfl, fd_wantL_step hq h⟩
    · cases h

/-! ## The scan of one block, forward -/

/-- **The scan of one block keeps what the walk looks for, forward.** What the state before
the scan of the events before `i` looks for in the trace of those events followed by `R`, the
state after the scan looks for in `R`. -/
theorem fd_scan (prog : Prog) (la ea : Var) (el : Pos) (b : Nat)
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE) (tL tE : TEv) (R : List TEv) :
    ∀ (i : Nat) (s : WState),
      fd_WantL prog la s.ld (prog.evBefore b i ++ R) tL →
      fd_WantE prog ea (ea.loadT el.blk el.idx) s.passed s.ed (prog.evBefore b i ++ R) tE →
      fd_WantL prog la (prog.scanState la ea el b s i).ld R tL ∧
        fd_WantE prog ea (ea.loadT el.blk el.idx) (prog.scanState la ea el b s i).passed
          (prog.scanState la ea el b s i).ed R tE := by
  intro i
  induction i with
  | zero =>
    intro s hL hE
    rw [Prog.evBefore_zero, List.nil_append] at hL hE
    exact ⟨hL, hE⟩
  | succ i ih =>
    intro s hL hE
    by_cases hdone : (s.ld.isSome && s.ed.isSome) = true
    · rw [prog.scanState_done hdone]
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hdone
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hdone
      rw [hx] at hL ⊢
      rw [hy] at hE ⊢
      refine ⟨fd_wantL_some _ hL, ?_⟩
      rcases hE with ⟨hp, h⟩ | ⟨-, h, -⟩
      · exact .inl ⟨hp, fd_wantL_some _ h⟩
      · cases h
    · by_cases hpos : (⟨b, i⟩ : Pos) = el
      · rw [prog.scanState_el hdone hpos]
        subst hpos
        simp only at hel ih ⊢
        rw [prog.evBefore_succ, hel] at hL hE
        dsimp only at hL hE
        rw [Var.loadE_toT, List.cons_append] at hL hE
        refine ih _ (fd_wantL_cons (Var.loadT_stores ..) hL) ?_
        show fd_WantE prog ea _ true s.ed _ tE
        rcases hE with ⟨-, h⟩ | ⟨-, ho, B, T', hT, hB, hf⟩
        · exact .inl ⟨rfl, fd_wantL_cons (Var.loadT_stores ..) h⟩
        · cases B with
          | nil =>
            simp only [List.nil_append, List.cons.injEq] at hT
            obtain ⟨-, rfl⟩ := hT
            exact .inl ⟨rfl, .inr ⟨ho, hf⟩⟩
          | cons x B =>
            simp only [List.cons_append, List.cons.injEq] at hT
            exact absurd (hT.1 ▸ List.mem_cons_self ..) hB
      · rw [prog.scanState_other hdone hpos]
        rw [prog.evBefore_succ] at hL hE
        cases he : (prog.events b)[i]? with
        | none =>
          rw [he] at hL hE
          dsimp only at hL hE
          rw [prog.scanStep_none la ea he]
          exact ih s hL hE
        | some e =>
          rw [he] at hL hE
          dsimp only at hL hE
          rw [List.cons_append] at hL hE
          have hq := prog.evT_of he
          have hst : ∀ v, prog.stores v ⟨b, i⟩ = (e.toT b i).stores v := by
            intro v; rw [Prog.stores_eq, he, Event.toT_stores]
          have hne : e.toT b i ≠ ea.loadT el.blk el.idx := by
            intro h
            obtain ⟨h1, h2⟩ := Event.toT_eq_loadT h
            exact hpos (by rw [h1, h2])
          refine ih _ ?_ ?_
          · rw [prog.scanStep_ld, hst]
            exact fd_wantL_step hq hL
          · rw [prog.scanStep_ed, prog.scanStep_passed, hst]
            exact fd_wantE_step hq hne hE

/-! ## The walk along a run -/

/-- **The walk follows a run back.** A walk that stands at event `end_` of the block a run
`P` stands in, and looks for what the run reads behind that event, finds two stores whose
events are those the run reads. -/
theorem fd_found_run (prog : Prog) {la ea : Var} {el : Pos}
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE) {tL tE : TEv} :
    ∀ {P : List Visit}, Valid prog P → ∀ (s : WState) (end_ : Nat), s.b = here P →
      fd_WantL prog la s.ld (prog.tailOf P end_) tL →
      fd_WantE prog ea (ea.loadT el.blk el.idx) s.passed s.ed (prog.tailOf P end_) tE →
      ∃ dL dE, prog.evT dL = some tL ∧ prog.evT dE = some tE ∧
        prog.Found la ea el dL dE s end_ := by
  intro P hv
  induction hv with
  | nil =>
    intro s end_ hb hL hE
    have hb0 : s.b = 0 := hb
    simp only [Prog.tailOf] at hL hE
    obtain ⟨hL', hE'⟩ := fd_scan prog la ea el 0 hel tL tE [] end_ s
      (by rwa [List.append_nil]) (by rwa [List.append_nil])
    rcases hL' with ⟨dL, hdL, htL⟩ | ⟨-, h⟩
    · rcases hE' with ⟨-, ⟨dE, hdE, htE⟩ | ⟨-, h⟩⟩ | ⟨-, -, B, T', h, -⟩
      · refine ⟨dL, dE, htL, htE, .here ?_ ?_⟩
        · rw [hb0]; exact hdL
        · rw [hb0]; exact hdE
      · simp at h
      · simp at h
    · simp at h
  | @cons v rest _ hedge ih =>
    intro s end_ hb hL hE
    have hb' : s.b = v.blk := hb
    simp only [Prog.tailOf] at hL hE
    obtain ⟨hL', hE'⟩ := fd_scan prog la ea el v.blk hel tL tE _ end_ s hL hE
    obtain ⟨e, hek, hep⟩ := hedge
    have hp : here rest ∈ prog.preds v.blk :=
      List.mem_map.mpr ⟨e, List.mem_of_getElem? hek, hep⟩
    have hlen := Prog.tailOf_len prog rest
    obtain ⟨dL, dE, h1, h2, hfd⟩ :=
      ih { prog.scanState la ea el v.blk s end_ with b := here rest } (prog.len (here rest)) rfl
        (by rw [hlen]; exact fd_wantL_cons rfl hL')
        (by rw [hlen]; exact fd_wantE_cons rfl (Var.enter_ne_loadT ea el.blk el.idx v.blk v.k) hE')
    refine ⟨dL, dE, h1, h2, .step (by rw [hb']; exact hp) ?_⟩
    rw [hb']
    exact hfd

/-! ## The latest executions of the two loads -/

/-- The latest visit of a block that a run's walk passes: the visits after it avoid the block. -/
theorem fd_latest {b : Nat} (path : List Visit) (h : b ∈ Prog.blocksOf path) :
    ∃ E P0, path = E ++ P0 ∧ here P0 = b ∧ ∀ w ∈ E, w.blk ≠ b := by
  by_cases hm : b ∈ path.map Visit.blk
  · obtain ⟨Rpost, kw, Rpre, rfl, hpost⟩ := split_visit hm
    exact ⟨Rpost, ⟨b, kw⟩ :: Rpre, rfl, rfl, hpost⟩
  · have hb : b = 0 := by
      simp only [Prog.blocksOf, List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact absurd h hm
      · exact h
    refine ⟨path, [], by simp, hb ▸ rfl, fun w hw hwb => hm ?_⟩
    exact List.mem_map.mpr ⟨w, hw, hwb⟩

/-- The trace of a block's events before the `k`-th, split at an event before it. The events
in front are later events of the block. -/
theorem fd_evBefore_event (prog : Prog) {b i : Nat} {e : Event} (h : (prog.events b)[i]? = some e) :
    ∀ k, i < k → ∃ B, prog.evBefore b k = B ++ e.toT b i :: prog.evBefore b i ∧
      ∀ t ∈ B, (∀ x y, t = TEv.loadU x y → i < y) ∧ (∀ x y, t = TEv.loadS x y → i < y)
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, hk => by
    rw [prog.evBefore_succ]
    by_cases hik : i = k
    · subst hik
      rw [h]
      exact ⟨[], rfl, by simp⟩
    · obtain ⟨B, hB, hB'⟩ := fd_evBefore_event prog h k (by omega)
      cases he : (prog.events b)[k]? with
      | none => exact ⟨B, hB, hB'⟩
      | some e' =>
        refine ⟨e'.toT b k :: B, by rw [hB]; rfl, ?_⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · constructor <;> intro x y hxy <;> cases e' <;> simp [Event.toT] at hxy <;> omega
        · exact hB' t ht

/-- The trace of a block's events holds loads of that block only. -/
theorem fd_evBefore_blk (prog : Prog) (b : Nat) :
    ∀ k, ∀ t ∈ prog.evBefore b k,
      (∀ x y, t = TEv.loadU x y → x = b) ∧ (∀ x y, t = TEv.loadS x y → x = b)
  | 0, t, ht => by simp [Prog.evBefore_zero] at ht
  | k + 1, t, ht => by
    rw [prog.evBefore_succ] at ht
    cases he : (prog.events b)[k]? with
    | none =>
      rw [he] at ht
      exact fd_evBefore_blk prog b k t ht
    | some e =>
      rw [he] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · constructor <;> intro x y hxy <;> cases e <;> simp [Event.toT] at hxy <;> omega
      · exact fd_evBefore_blk prog b k t ht

/-- Two blocks that dominate each other are one block. -/
theorem fd_dom_antisymm {prog : Prog} {a b : Nat} (hab : prog.Dom a b) (hba : prog.Dom b a)
    {ns : List Nat} (hw : prog.Walk b ns) : a = b := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨X, Y, hXY, haY⟩ := list_last (hab ns hw)
  have hb := hba _ (hw.prefix_walk X a Y hXY)
  have hbY : b ∈ Y := by
    rcases List.mem_cons.mp hb with h | h
    · exact absurd h.symm hne
    · exact h
  obtain ⟨Y1, Y2, hY, -⟩ := list_first hbY
  have ha := hab _ (hw.prefix_walk (X ++ a :: Y1) b Y2 (by rw [hXY, hY]; simp))
  rcases List.mem_cons.mp ha with h | h
  · exact hne h
  · exact haY (by rw [hY]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))

/-- After its latest visit of `ll`, a run to `c` does not visit a block `el` that dominates
`ll` either: else it would reach `c` from `el` without `ll`, and some walk reaches `el`
without `ll`. -/
theorem fd_avoid_el {prog : Prog} {ll el : Nat} (hne : el ≠ ll) (hd : prog.Dom el ll)
    (hll : ll < prog.n) (hreach : ∀ b, b < prog.n → ∃ ns, prog.Walk b ns)
    {E P0 : List Visit} (hw : prog.Walk (here (E ++ P0)) (Prog.blocksOf (E ++ P0)))
    (hlc : prog.Dom ll (here (E ++ P0))) (hE : ∀ w ∈ E, w.blk ≠ ll) :
    ∀ w ∈ E, w.blk ≠ el := by
  intro w hw' hwe
  have hnd : ¬ prog.Dom ll el := by
    intro h
    obtain ⟨ns, hns⟩ := hreach ll hll
    exact hne (fd_dom_antisymm hd h hns)
  simp only [Prog.Dom, Classical.not_forall] at hnd
  obtain ⟨ns, hns, hlns⟩ := hnd
  obtain ⟨Z, rfl⟩ := hns.head
  have hm : el ∈ E.map Visit.blk := List.mem_map.mpr ⟨w, hw', hwe⟩
  obtain ⟨E1, E2, hE12, -⟩ := list_first hm
  have hw2 := hw.replace E1 el (E2 ++ Prog.blocksOf P0) Z
    (by rw [Prog.blocksOf_append, hE12]; simp) hns
  have := hlc _ hw2
  simp only [List.mem_append, List.mem_cons] at this
  rcases this with h | h | h
  · have : ll ∈ E.map Visit.blk := by rw [hE12]; exact List.mem_append_left _ h
    obtain ⟨x, hx, hxl⟩ := List.mem_map.mp this
    exact hE x hx hxl
  · exact hne h.symm
  · exact hlns (List.mem_cons_of_mem _ h)

/-- **The two loads in the run.** The later load `ll`'s latest execution stands in the run's
latest visit of its block, `P0`, and the earlier load's latest execution is behind it. -/
theorem fd_reads (prog : Prog) (hf : prog.WfFacts) {la ea : Var} (hne : la ≠ ea) {ll el : Pos}
    (hll : (prog.events ll.blk)[ll.idx]? = some la.loadE)
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE)
    (horder : (el.blk = ll.blk ∧ el.idx < ll.idx) ∨ (el.blk ≠ ll.blk ∧ prog.Dom el.blk ll.blk))
    {path : List Visit} (hv : Valid prog path)
    (hlc : prog.Dom ll.blk (here path)) (hec : prog.Dom el.blk (here path)) :
    ∃ P0 T1 B T', Valid prog P0 ∧ here P0 = ll.blk ∧
      prog.trace path = T1 ++ la.loadT ll.blk ll.idx :: prog.tailOf P0 ll.idx ∧
      la.loadT ll.blk ll.idx ∉ T1 ∧ ea.loadT el.blk el.idx ∉ T1 ∧
      prog.tailOf P0 ll.idx = B ++ ea.loadT el.blk el.idx :: T' ∧
      ea.loadT el.blk el.idx ∉ B := by
  have hw := Prog.valid_walk hv
  obtain ⟨E, P0, rfl, hh0, hE⟩ := fd_latest path (hlc _ hw)
  have hv0 : Valid prog P0 := Prog.valid_suffix E hv
  have hEe : ∀ w ∈ E, w.blk ≠ el.blk := by
    rcases horder with ⟨hb, -⟩ | ⟨hb, hd⟩
    · rw [hb]; exact hE
    · exact fd_avoid_el hb hd (prog.events_lt hll) hf.reach hw hlc hE
  obtain ⟨X, hX, hXl⟩ := prog.trace_append_avoid (b := ll.blk) E P0 hE
  obtain ⟨X', hX', hXe⟩ := prog.trace_append_avoid (b := el.blk) E P0 hEe
  have hXX : X' = X := List.append_cancel_right (hX'.symm.trans hX)
  rw [hXX] at hXe
  obtain ⟨A, hA, hA'⟩ := prog.trace_event (path := P0) (i := ll.idx) (by rw [hh0]; exact hll)
  rw [hh0, Var.loadE_toT] at hA
  rw [hh0] at hA'
  have hlX : la.loadT ll.blk ll.idx ∉ X := Var.loadT_not_mem hXl la (by simp)
  have hlA : la.loadT ll.blk ll.idx ∉ A := Var.loadT_not_mem hA' la (by simp)
  have heX : ea.loadT el.blk el.idx ∉ X := Var.loadT_not_mem hXe ea (by simp)
  have heA : ea.loadT el.blk el.idx ∉ A := by
    apply Var.loadT_not_mem hA' ea
    rintro ⟨h1, h2⟩
    rcases horder with ⟨-, h⟩ | ⟨h, -⟩
    · omega
    · exact h h1
  refine ⟨P0, X ++ A, ?_⟩
  have htr : prog.trace (E ++ P0) = (X ++ A) ++ la.loadT ll.blk ll.idx :: prog.tailOf P0 ll.idx := by
    rw [hX, hA, List.append_assoc]
  have hT1 : ∀ t, t ∉ X → t ∉ A → t ∉ X ++ A := fun t h1 h2 h => by
    rcases List.mem_append.mp h with h | h
    · exact h1 h
    · exact h2 h
  rcases horder with ⟨hb, hlt⟩ | ⟨hb, hd⟩
  · /- The same block: the earlier load is earlier in the latest visit. -/
    have hel' : (prog.events ll.blk)[el.idx]? = some ea.loadE := by rw [← hb]; exact hel
    obtain ⟨B, hB, hB'⟩ := fd_evBefore_event prog hel' ll.idx hlt
    obtain ⟨R, hR⟩ := prog.tailOf_split P0 ll.idx
    rw [hh0, hB] at hR
    refine ⟨B, prog.evBefore ll.blk el.idx ++ R, hv0, hh0, htr, hT1 _ hlX hlA, hT1 _ heX heA,
      ?_, ?_⟩
    · rw [hR, Var.loadE_toT, hb]; simp
    · rw [hb]
      exact Var.loadT_not_mem hB' ea (by simp)
  · /- A block that dominates: the latest visit of it is before the later load's. -/
    cases P0 with
    | nil =>
      exfalso
      simp only [here] at hh0
      have : el.blk ∈ [0] := hd [0] (hh0 ▸ .start)
      simp only [List.mem_singleton] at this
      exact hb (this.trans hh0)
    | cons v0 rest =>
      simp only [here] at hh0
      have hmem : el.blk ∈ Prog.blocksOf rest := by
        have := hec _ hw
        rw [Prog.blocksOf_append] at this
        simp only [List.mem_append] at this
        rcases this with h | h
        · obtain ⟨x, hx, hxe⟩ := List.mem_map.mp h
          exact absurd hxe (hEe x hx)
        · have h' : el.blk ∈ v0.blk :: Prog.blocksOf rest := h
          rcases List.mem_cons.mp h' with h | h
          · exact absurd (h.trans hh0) hb
          · exact h
      obtain ⟨E2, P1, hrest, hh1, hE2⟩ := fd_latest rest hmem
      obtain ⟨X2, hX2, hX2e⟩ := prog.trace_append_avoid (b := el.blk) E2 P1 hE2
      obtain ⟨A1, hA1, hA1'⟩ := prog.trace_event (path := P1) (i := el.idx) (by rw [hh1]; exact hel)
      rw [hh1, Var.loadE_toT] at hA1
      rw [hh1] at hA1'
      refine ⟨prog.evBefore v0.blk ll.idx ++ TEv.enter v0.blk v0.k :: X2 ++ A1,
        prog.tailOf P1 el.idx, hv0, hh0, htr, hT1 _ hlX hlA, hT1 _ heX heA, ?_, ?_⟩
      · show prog.evBefore v0.blk ll.idx ++ TEv.enter v0.blk v0.k :: prog.trace rest = _
        rw [hrest, hX2, hA1]
        simp
      · intro h
        simp only [List.mem_append, List.mem_cons] at h
        rcases h with (h | h | h) | h
        · have := fd_evBefore_blk prog v0.blk ll.idx _ h
          cases ea
          · exact hb ((this.1 _ _ rfl).trans hh0)
          · exact hb ((this.2 _ _ rfl).trans hh0)
        · exact Var.enter_ne_loadT ea el.blk el.idx v0.blk v0.k h.symm
        · exact Var.loadT_not_mem hX2e ea (by simp) h
        · exact Var.loadT_not_mem hA1' ea (by simp) h

/-! ## Which load is later -/

/-- **The order of the two loads.** Of two loads whose blocks both dominate the end of a walk,
one is later: in the same block at a higher index, or in a block that the other one's block
strictly dominates. `pairLoadBefore` does not skip the walk from the later one. -/
theorem fd_order {prog : Prog} (hf : prog.WfFacts) {pl gl : Pos}
    (hpe : (prog.events pl.blk)[pl.idx]? = some .loadU)
    (hge : (prog.events gl.blk)[gl.idx]? = some .loadS)
    {c : Nat} (hpd : prog.Dom pl.blk c) (hgd : prog.Dom gl.blk c) {ns : List Nat}
    (hw : prog.Walk c ns) :
    (prog.loadBefore pl gl = false ∧
        ((gl.blk = pl.blk ∧ gl.idx < pl.idx) ∨ (gl.blk ≠ pl.blk ∧ prog.Dom gl.blk pl.blk))) ∨
      (prog.loadBefore gl pl = false ∧
        ((pl.blk = gl.blk ∧ pl.idx < gl.idx) ∨ (pl.blk ≠ gl.blk ∧ prog.Dom pl.blk gl.blk))) := by
  by_cases hb : pl.blk = gl.blk
  · have hi : pl.idx ≠ gl.idx := by
      intro hi
      rw [hb, hi, hge] at hpe
      cases hpe
    by_cases hlt : gl.idx < pl.idx
    · refine .inl ⟨?_, .inl ⟨hb.symm, hlt⟩⟩
      unfold Prog.loadBefore
      rw [ite_eq_left hb]
      exact decide_eq_false (by omega)
    · refine .inr ⟨?_, .inl ⟨hb, by omega⟩⟩
      unfold Prog.loadBefore
      rw [ite_eq_left hb.symm]
      exact decide_eq_false hlt
  · obtain ⟨nsp, hnsp⟩ := hf.reach _ (prog.events_lt hpe)
    obtain ⟨nsg, hnsg⟩ := hf.reach _ (prog.events_lt hge)
    rcases Prog.Dom.chain hpd hgd hw with h | h
    · refine .inr ⟨?_, .inr ⟨hb, h⟩⟩
      unfold Prog.loadBefore
      rw [ite_eq_right (Ne.symm hb)]
      cases hd : prog.dominates gl.blk pl.blk
      · rfl
      · exact absurd (fd_dom_antisymm h ((prog.dominates_iff hf.pos _ _).mp hd) hnsg) hb
    · refine .inl ⟨?_, .inr ⟨Ne.symm hb, h⟩⟩
      unfold Prog.loadBefore
      rw [ite_eq_right hb]
      cases hd : prog.dominates pl.blk gl.blk
      · rfl
      · exact absurd (fd_dom_antisymm h ((prog.dominates_iff hf.pos _ _).mp hd) hnsp).symm hb

/-! ## The values the loads read -/

/-- A trace with no store into the pointer leaves it with no value. -/
theorem fd_memU_none (prog : Prog) :
    ∀ (T : List TEv), (∀ t ∈ T, t.stores .u = false) → prog.memU T = none
  | [], _ => rfl
  | t :: T, h => by
    have ht := h t (List.mem_cons_self ..)
    have ih := fd_memU_none prog T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases t <;> simp_all [TEv.stores, Prog.memU]

/-- A trace with no store into the second result leaves it with no value. -/
theorem fd_memS_none (prog : Prog) :
    ∀ (T : List TEv), (∀ t ∈ T, t.stores .s = false) → prog.memS T = none
  | [], _ => rfl
  | t :: T, h => by
    have ht := h t (List.mem_cons_self ..)
    have ih := fd_memS_none prog T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases t with
    | allocS z => simp [TEv.stores] at ht
    | _ => simp_all [TEv.stores, Prog.memS]

/-- A value of the pointer after a trace is what its first store brings. -/
theorem fd_memU (prog : Prog) {T : List TEv} (hc : ∀ t ∈ T, t.constOk = true) {v : PV}
    (h : prog.memU T = some v) : ∃ t, T.find? (TEv.stores .u) = some t ∧ t.valU = some v := by
  cases hf : T.find? (TEv.stores .u) with
  | some t => exact ⟨t, rfl, by rw [← prog.memU_of_find T hc hf]; exact h⟩
  | none =>
    rw [fd_memU_none prog T (fun t ht => by simpa using List.find?_eq_none.mp hf t ht)] at h
    cases h

/-- A value of the second result after a trace is what its first store brings. -/
theorem fd_memS (prog : Prog) {T : List TEv} (hc : ∀ t ∈ T, t.constOk = true) {w : SV}
    (h : prog.memS T = some w) : ∃ t, T.find? (TEv.stores .s) = some t ∧ t.valS = some w := by
  cases hf : T.find? (TEv.stores .s) with
  | some t => exact ⟨t, rfl, by rw [← prog.memS_of_find T hc hf]; exact h⟩
  | none =>
    rw [fd_memS_none prog T (fun t ht => by simpa using List.find?_eq_none.mp hf t ht)] at h
    cases h

/-- The latest execution of a load of the pointer reads what the pointer holds behind it. -/
theorem fd_evalP_at (prog : Prog) (hfu : prog.fu = true) {b i : Nat} {A T : List TEv}
    (hA : TEv.loadU b i ∉ A) : prog.evalP (A ++ TEv.loadU b i :: T) (.load b i) = prog.memU T := by
  rw [prog.evalP_load_skip b i A _ (fun t ht h => hA (h ▸ ht))]
  simp only [Prog.evalP, and_self, ite_true, hfu]

/-- The latest execution of a load of the second result reads what it holds behind it. -/
theorem fd_evalS_at (prog : Prog) (hfs : prog.fs = true) {b i : Nat} {A T : List TEv}
    (hA : TEv.loadS b i ∉ A) : prog.evalS (A ++ TEv.loadS b i :: T) (.load b i) = prog.memS T := by
  rw [prog.evalS_load_skip b i A _ (fun t ht h => hA (h ▸ ht))]
  simp only [Prog.evalS, and_self, ite_true, hfs]

/-- A store of the pointer whose event is `t` stores the operand and check that `t` brings. -/
theorem fd_storedU {prog : Prog} {d : Pos} {t : TEv} (hd : prog.evT d = some t)
    (ht : t.stores .u = true) :
    ∃ op chk, prog.storedU d = some (op, chk) ∧ t.valU = op.constVal.bind chk.apply := by
  unfold Prog.evT at hd
  cases he : (prog.events d.blk)[d.idx]? with
  | none => rw [he] at hd; cases hd
  | some e =>
    rw [he, Option.map_some, Option.some.injEq] at hd
    subst hd
    rw [Event.toT_stores] at ht
    cases hu : e.intoU with
    | none => simp [Event.stores, hu] at ht
    | some x =>
      obtain ⟨op, chk⟩ := x
      refine ⟨op, chk, ?_, Event.valU_toT hu _ _⟩
      simp [Prog.storedU, Prog.eventAt, he, hu]

/-- A store of the second result whose event is `t` stores the operand that `t` brings. -/
theorem fd_storedS {prog : Prog} {d : Pos} {t : TEv} (hd : prog.evT d = some t)
    (ht : t.stores .s = true) :
    ∃ sop, prog.storedS d = some sop ∧ t.valS = sop.constVal := by
  unfold Prog.evT at hd
  cases he : (prog.events d.blk)[d.idx]? with
  | none => rw [he] at hd; cases hd
  | some e =>
    rw [he, Option.map_some, Option.some.injEq] at hd
    subst hd
    rw [Event.toT_stores] at ht
    cases hu : e.intoS with
    | none => simp [Event.stores, hu] at ht
    | some sop =>
      refine ⟨sop, ?_, Event.valS_toT hu _ _⟩
      simp [Prog.storedS, Prog.eventAt, he, hu]

/-- **The stores two loads read in a run are a pair that `pairStores` walks to.** -/
theorem Prog.pair_value (prog : Prog) (hf : prog.WfFacts) {path : List Visit}
    (hv : Valid prog path) {pl gl : Pos}
    (hpe : (prog.events pl.blk)[pl.idx]? = some .loadU)
    (hge : (prog.events gl.blk)[gl.idx]? = some .loadS)
    (hpd : prog.Dom pl.blk (here path)) (hgd : prog.Dom gl.blk (here path))
    (hfu : prog.fu = true) (hfs : prog.fs = true) {v : PV} {w : SV}
    (hp : prog.evalP (prog.trace path) (.load pl.blk pl.idx) = some v)
    (hg : prog.evalS (prog.trace path) (.load gl.blk gl.idx) = some w) :
    ∃ pd gd, prog.PS pl gl pd gd ∧ ∃ op chk sop, prog.storedU pd = some (op, chk) ∧
      prog.storedS gd = some sop ∧ op.isConst = true ∧ sop.isConst = true ∧
      op.constVal.bind chk.apply = some v ∧ sop.constVal = some w := by
  have hpe' : (prog.events pl.blk)[pl.idx]? = some Var.u.loadE := hpe
  have hge' : (prog.events gl.blk)[gl.idx]? = some Var.s.loadE := hge
  have hT := prog.trace_constOk hf.consts path
  rcases fd_order hf hpe hge hpd hgd (Prog.valid_walk hv) with ⟨hb, horder⟩ | ⟨hb, horder⟩
  · /- The pointer's load is the later one. -/
    obtain ⟨P0, T1, B, T', hv0, hh0, htr, hl1, he1, htail, heB⟩ :=
      fd_reads prog hf (la := .u) (ea := .s) (by decide) hpe' hge' horder hv hpd hgd
    simp only [Var.loadT] at htr hl1 he1 htail heB
    rw [htr] at hp hg hT
    rw [fd_evalP_at prog hfu hl1] at hp
    rw [htail, ← List.cons_append, ← List.append_assoc] at hg
    rw [fd_evalS_at prog hfs (by
      intro h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact he1 h
      · cases h
      · exact heB h)] at hg
    have hTL : ∀ t ∈ prog.tailOf P0 pl.idx, t.constOk = true :=
      fun t ht => hT t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    have hTE : ∀ t ∈ T', t.constOk = true :=
      fun t ht => hTL t (by rw [htail]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    obtain ⟨tL, hfL, hvL⟩ := fd_memU prog hTL hp
    obtain ⟨tE, hfE, hvE⟩ := fd_memS prog hTE hg
    obtain ⟨dL, dE, h1, h2, hfd⟩ := fd_found_run prog hge' hv0 ⟨pl.blk, none, none, false⟩ pl.idx
      hh0.symm (.inr ⟨rfl, hfL⟩) (.inr ⟨rfl, rfl, B, T', htail, heB, hfE⟩)
    obtain ⟨op, chk, hU, hvalU⟩ := fd_storedU h1 (List.find?_some hfL)
    obtain ⟨sop, hS, hvalS⟩ := fd_storedS h2 (List.find?_some hfE)
    refine ⟨dL, dE, .inl ⟨hb, hfd⟩, op, chk, sop, hU, hS, (prog.storedU_const hf hU).1,
      prog.storedS_const hf hS, ?_, ?_⟩
    · rw [← hvalU, hvL]
    · rw [← hvalS, hvE]
  · /- The second result's load is the later one. -/
    obtain ⟨P0, T1, B, T', hv0, hh0, htr, hl1, he1, htail, heB⟩ :=
      fd_reads prog hf (la := .s) (ea := .u) (by decide) hge' hpe' horder hv hgd hpd
    simp only [Var.loadT] at htr hl1 he1 htail heB
    rw [htr] at hp hg hT
    rw [fd_evalS_at prog hfs hl1] at hg
    rw [htail, ← List.cons_append, ← List.append_assoc] at hp
    rw [fd_evalP_at prog hfu (by
      intro h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact he1 h
      · cases h
      · exact heB h)] at hp
    have hTL : ∀ t ∈ prog.tailOf P0 gl.idx, t.constOk = true :=
      fun t ht => hT t (List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    have hTE : ∀ t ∈ T', t.constOk = true :=
      fun t ht => hTL t (by rw [htail]; exact List.mem_append_right _ (List.mem_cons_of_mem _ ht))
    obtain ⟨tL, hfL, hvL⟩ := fd_memS prog hTL hg
    obtain ⟨tE, hfE, hvE⟩ := fd_memU prog hTE hp
    obtain ⟨dL, dE, h1, h2, hfd⟩ := fd_found_run prog hpe' hv0 ⟨gl.blk, none, none, false⟩ gl.idx
      hh0.symm (.inr ⟨rfl, hfL⟩) (.inr ⟨rfl, rfl, B, T', htail, heB, hfE⟩)
    obtain ⟨sop, hS, hvalS⟩ := fd_storedS h1 (List.find?_some hfL)
    obtain ⟨op, chk, hU, hvalU⟩ := fd_storedU h2 (List.find?_some hfE)
    refine ⟨dE, dL, .inr ⟨hb, hfd⟩, op, chk, sop, hU, hS, (prog.storedU_const hf hU).1,
      prog.storedS_const hf hS, ?_, ?_⟩
    · rw [← hvalU, hvE]
    · rw [← hvalS, hvL]

end Molint.Memory
