import Molint.Memory.SoundStep

/-!
# The end of the recursion

A pair with no φ-node, and not two loads, is judged whole by `badP` and `badS`.
This file turns that judgment into a run: the pair of constants holds in any run, and
one load is read, by a run, as the store that the judgment found.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- **A load of the second result that a walk reads has a run.** The same as
`run_of_load_u`, for the second result. -/
theorem Prog.run_of_load_s (prog : Prog) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    (hreach : ∀ b, b < prog.n → ∃ ns, prog.Walk b ns) (hc : prog.ConstOps) (hfs : prog.fs = true)
    {b i c : Nat} (hl : (prog.events b)[i]? = some .loadS) (hb : b < prog.n)
    (hdom : prog.Dom b c) {ns : List Nat} (hw : prog.Walk c ns) {d : Pos}
    (hd : prog.Reads .s d b i) :
    ∃ path, Valid prog path ∧ here path = c ∧
      prog.evalS (prog.trace path) (.load b i) =
        ((prog.events d.blk)[d.idx]?).bind fun e => (e.toT d.blk d.idx).valS := by
  obtain ⟨path0, hv0, hh0, hf⟩ := prog.reads_run .s hpred hreach hd hb
  obtain ⟨ev, hev, -⟩ := prog.reads_event .s hd
  obtain ⟨ext, hv, hh, hne⟩ := Prog.extend_avoid hdom hw hv0 hh0
  obtain ⟨X, hX, hX'⟩ := prog.trace_append_avoid (b := b) ext path0 hne
  obtain ⟨A, hA, hA'⟩ := prog.trace_event (path := path0) (i := i) (by rw [hh0]; exact hl)
  refine ⟨ext ++ path0, hv, hh, ?_⟩
  rw [hX, Prog.evalS_load_skip prog b i X _ (fun t ht h => by
    have := (hX' t ht).2 b i h
    exact this rfl)]
  rw [hA, hh0, Prog.evalS_load_skip prog b i A _ (fun t ht h => by
    have := (hA' t ht).2 b i h
    exact absurd this.2 (Nat.lt_irrefl _))]
  simp only [Event.toT, Prog.evalS, and_self, ite_true, hfs]
  rw [hev, Option.map_some] at hf
  have hT : ∀ t ∈ prog.tailOf path0 i, t.constOk = true := by
    intro t ht
    apply prog.trace_constOk hc path0 t
    rw [hA]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  rw [prog.memS_of_find _ hT hf, hev]
  rfl

theorem Prog.wholeFuel_pos (prog : Prog) : ∃ f, prog.wholeFuel = f + 1 := by
  unfold Prog.wholeFuel
  have : 0 < (prog.n + 2) * (prog.size + 2) := Nat.mul_pos (by omega) (by omega)
  exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩

/-- A pointer judged nil, whose operand is a constant: the value it brings is a reported nil. -/
theorem isP_const_reported {prog : Prog} {f : Nat} {vis : List Nat} {lv : List Pos} {op : PRef}
    {chk : Check} (hc : op.isConst = true) (hd : op.deadFree chk = true)
    (h : prog.isP f vis lv op chk = true) :
    ∃ v, op.constVal.bind chk.apply = some v ∧ v.reportable = true := by
  cases f with
  | zero => simp [Prog.isP] at h
  | succ f =>
    cases chk <;> cases op <;> simp_all [PRef.isConst, PRef.deadFree, Prog.isP, PRef.constVal,
      Check.apply, PV.reportable]

/-- The value of a store, read from its event, is the value of its operand with its check. -/
theorem Prog.storedU_val {prog : Prog} {d : Pos} {op : PRef} {chk : Check}
    (h : prog.storedU d = some (op, chk)) :
    ((prog.events d.blk)[d.idx]?).bind (fun e => (e.toT d.blk d.idx).valU) =
      op.constVal.bind chk.apply := by
  unfold Prog.storedU Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h ⊢
    cases ev <;> simp [Event.intoU, Event.toT, TEv.valU] at h ⊢
    · obtain ⟨rfl, rfl⟩ := h
      rfl
    · obtain ⟨rfl, rfl⟩ := h
      rfl

theorem Prog.storedS_val {prog : Prog} {d : Pos} {op : SRef}
    (h : prog.storedS d = some op) :
    ((prog.events d.blk)[d.idx]?).bind (fun e => (e.toT d.blk d.idx).valS) = op.constVal := by
  unfold Prog.storedS Prog.eventAt at h
  cases hev : (prog.events d.blk)[d.idx]? with
  | none => simp [hev] at h
  | some ev =>
    simp only [hev, Option.bind_some] at h ⊢
    cases ev <;> simp [Event.intoS, Event.toT, TEv.valS] at h ⊢
    · rename_i z
      cases z <;> simp at h <;> subst h <;> rfl
    · subst h
      rfl

/-- A pointer that is a load, judged nil: a store that reaches it brings a reported nil. -/
theorem badP_load {prog : Prog} (hf : prog.WfFacts) {b i : Nat} {p : Alt}
    (hr : p.ref = .load b i) (hfl : p.flag = false) (h : prog.badP p = true) :
    prog.fu = true ∧ ∃ d, prog.Reads .u d b i ∧ ∃ v, ((prog.events d.blk)[d.idx]?).bind
      (fun e => (e.toT d.blk d.idx).valU) = some v ∧ v.reportable = true := by
  unfold Prog.badP at h
  rw [hfl, hr] at h
  simp only [Bool.false_and, Bool.or_false] at h
  obtain ⟨f, hw⟩ := prog.wholeFuel_pos
  rw [hw] at h
  simp only [Prog.isP, List.not_mem_nil, if_false, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hfu, d, hd, hh⟩ := h
  refine ⟨hfu, d, prog.storesReaching_reads .u hd, ?_⟩
  cases hs : prog.storedU d with
  | none => simp [hs] at hh
  | some oc =>
    obtain ⟨op, chk⟩ := oc
    simp only [hs] at hh
    obtain ⟨hc, hdd⟩ := prog.storedU_facts hf hs
    obtain ⟨v, hv, hrep⟩ := isP_const_reported hc hdd hh
    exact ⟨v, by rw [prog.storedU_val hs]; exact hv, hrep⟩

/-- A second result that is a load, judged bad: a store that reaches it brings the bad constant. -/
theorem badS_load {prog : Prog} (hf : prog.WfFacts) {b i : Nat}
    (h : prog.badS (.load b i) = true) :
    prog.fs = true ∧ ∃ d, prog.Reads .s d b i ∧ ((prog.events d.blk)[d.idx]?).bind
      (fun e => (e.toT d.blk d.idx).valS) = some .bad := by
  unfold Prog.badS at h
  obtain ⟨f, hw⟩ := prog.wholeFuel_pos
  rw [hw] at h
  simp only [Prog.isS, List.not_mem_nil, if_false, Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hfs, d, hd, hh⟩ := h
  refine ⟨hfs, d, prog.storesReaching_reads .s hd, ?_⟩
  cases hs : prog.storedS d with
  | none => simp [hs] at hh
  | some op =>
    simp only [hs] at hh
    have hc := prog.storedS_isConst hf hs
    rw [prog.storedS_val hs]
    cases f with
    | zero => simp [Prog.isS] at hh
    | succ f => cases op <;> simp_all [SRef.isConst, Prog.isS, SRef.constVal]


/-- A pointer that is a constant, judged bad, is reported whatever the trace is. -/
theorem badP_const {prog : Prog} {p : Alt} (hck : p.check = .absent) (hc : p.ref.isConst = true)
    (h : prog.badP p = true) (T : List TEv) : Alt.Reported prog T p := by
  unfold Prog.badP at h
  obtain ⟨f, hw⟩ := prog.wholeFuel_pos
  rw [hw] at h
  obtain ⟨ref, check, flag⟩ := p
  simp only at hck hc
  subst hck
  cases ref <;> cases flag <;>
    simp_all [PRef.isConst, Prog.isP, PRef.mayBeNil, Alt.Reported, Prog.evalAlt, Prog.evalP,
      Check.apply, PV.reportable]

/-- Where the rule ends, with no two loads, the pair holds. -/
theorem terminal_sound {prog : Prog} (hf : prog.WfFacts) {c : Nat} {p : Alt} {g : SRef}
    (hpos : Inv prog c p g) (hck : p.check = .absent)
    (hnp : ∀ z, p.ref ≠ .phi z) (hng : ∀ z, g ≠ .phi z)
    (hnot : p.ref.isLoad = false ∨ g.isLoad = false)
    (h : (prog.badP p && prog.badS g) = true) : Sat prog c p g := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨hbp, hbs⟩ := h
  obtain ⟨ns, hw⟩ := hf.reach c hpos.lt
  -- the second result
  have hS : g = .bad ∨ ∃ b i, g = .load b i := by
    cases g with
    | phi z => exact absurd rfl (hng z)
    | bad => exact .inl rfl
    | good | out =>
      obtain ⟨f, hwf⟩ := prog.wholeFuel_pos
      simp [Prog.badS, hwf, Prog.isS] at hbs
    | load b i => exact .inr ⟨b, i, rfl⟩
  rcases hS with rfl | ⟨b, i, rfl⟩
  · -- the second result is the bad constant
    cases hr : p.ref with
    | phi z => exact absurd hr (hnp z)
    | load b i =>
      have hfl : p.flag = false := by
        cases hf' : p.flag
        · rfl
        · have := hpos.flag hf'
          simp [hr, PRef.isLoad] at this
      obtain ⟨hfu, d, hd, v, hv, hrep⟩ := badP_load hf hr hfl hbp
      have hpl := hpos.placedP
      rw [hr] at hpl
      obtain ⟨hev, hdom⟩ := hpl
      have hev' : (prog.events b)[i]? = some .loadU := by
        simpa [Prog.eventAt] using hev
      have hb : b < prog.n := by
        rcases Option.isSome_iff_exists.mpr ⟨_, hev'⟩ with h
        exact prog.events_lt hev'
      obtain ⟨path, hv', hh, he⟩ := prog.run_of_load_u hf.predLt hf.reach hf.consts hfu hev' hb hdom hw hd
      refine ⟨path, hv', hh, ⟨v, ?_, hrep⟩, by simp [Prog.evalS]⟩
      simp only [Prog.evalAlt, hr, hck, he, hv, bind_absent, hfl, Bool.false_eq_true, ite_false]
      simp [Option.bind]
    | nilC | lit | out =>
      all_goals
        obtain ⟨path, hv', hh⟩ := Prog.valid_to hw
        exact ⟨path, hv', hh, badP_const hck (by rw [hr]; rfl) hbp _, by simp [Prog.evalS]⟩
  · -- the second result is a load
    have hpnl : p.ref.isLoad = false := by
      rcases hnot with h | h
      · exact h
      · simp [SRef.isLoad] at h
    obtain ⟨hfs, d, hd, hbad⟩ := badS_load hf hbs
    have hgl := hpos.placedS
    obtain ⟨hev, hdom⟩ := hgl
    have hev' : (prog.events b)[i]? = some .loadS := by
      simpa [Prog.eventAt] using hev
    have hb : b < prog.n := prog.events_lt hev'
    obtain ⟨path, hv', hh, he⟩ := prog.run_of_load_s hf.predLt hf.reach hf.consts hfs hev' hb hdom hw hd
    have hc : p.ref.isConst = true := by
      cases hr : p.ref <;> simp_all [PRef.isLoad, PRef.isConst]
    exact ⟨path, hv', hh, badP_const hck hc hbp _, by rw [he, hbad]⟩

end Molint.Memory
