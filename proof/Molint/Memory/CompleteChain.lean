import Molint.Memory.CompleteRead
import Molint.Memory.CompleteFound

/-!
# A run that returns the pair is a chain of the rule's steps

The converse of `pairGo_sound` (SoundMain.lean). A pair read at the end of a run, whose pointer is a
nil that the rule reports and whose second result is the bad constant in the run's trace, is a chain
of the rule's steps (`Reaches`). The proof is by induction on the run: the latest visit of the
φ-node's block names the edge, and the run before that visit is shorter.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Settling the check -/

/-- A pair that settling stops was checked to be not nil. -/
theorem ch_settle_stop {a a' : Alt} (h : a.settle = (a', true)) : a.check = .notNil := by
  obtain ⟨ref, check, flag⟩ := a
  cases check <;> cases ref <;> simp_all [Alt.settle]

/-- A check that `u != nil` held leaves no nil to report. -/
theorem ch_notNil_not_reported {prog : Prog} {T : List TEv} {a : Alt}
    (h : a.check = .notNil) : ¬ Alt.Reported prog T a := by
  rintro ⟨v, hv, hr⟩
  unfold Prog.evalAlt at hv
  rw [h] at hv
  cases ho : prog.evalP T a.ref with
  | none => simp [ho] at hv
  | some w =>
    cases w <;> cases hf : a.flag <;> simp [ho, hf, Check.apply] at hv <;>
      (subst hv; simp [PV.reportable] at hr)

/-- Settling a check reads the same nil: the settled pair is reported where the pair was. -/
theorem ch_reported_settle {prog : Prog} {T : List TEv} {a a' : Alt}
    (h : a.settle = (a', false)) (hr : Alt.Reported prog T a) : Alt.Reported prog T a' := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨hc, ⟨z, hz⟩, rfl⟩ | ⟨hc, hnp, rfl⟩
  · exact hr
  · obtain ⟨v, hv, hrep⟩ := hr
    refine ⟨v, ?_, hrep⟩
    unfold Prog.evalAlt at hv ⊢
    simp only [hz, hc, bind_absent] at hv ⊢
    cases ho : prog.evalP T (.phi z) with
    | none => simp [ho] at hv
    | some w =>
      simp only [ho, Option.bind_some] at hv ⊢
      cases hf : a.flag
      · simpa [hf] using hv
      · simpa [hf, isNil_idem] using hv
  · exact ⟨.nilC, by cases hf : a.flag <;> simp [Prog.evalAlt, Prog.evalP, Check.apply], rfl⟩

/-- A pair that a run reports settles without stopping, and the settled pair is reported. -/
theorem ch_settle_of_run {prog : Prog} {T : List TEv} {p0 : Alt}
    (h : Alt.Reported prog T p0) : ∃ p, p0.settle = (p, false) ∧ Alt.Reported prog T p := by
  rcases hs : p0.settle with ⟨p, nn⟩
  cases nn
  · exact ⟨p, rfl, ch_reported_settle hs h⟩
  · exact absurd h (ch_notNil_not_reported (ch_settle_stop hs))

/-! ## What a run reads -/

/-- With no check and no flag, the pointer of a pair is the value its reference reads. -/
theorem ch_reported_plain {prog : Prog} {T : List TEv} {p : Alt} (hck : p.check = .absent)
    (hfl : p.flag = false) (h : Alt.Reported prog T p) :
    ∃ v, prog.evalP T p.ref = some v ∧ v.reportable = true := by
  obtain ⟨v, hv, hrep⟩ := h
  unfold Prog.evalAlt at hv
  rw [hck, hfl, bind_absent] at hv
  cases ho : prog.evalP T p.ref with
  | none => simp [ho] at hv
  | some w =>
    simp [ho] at hv
    subst hv
    exact ⟨w, rfl, hrep⟩

/-- A pointer that is a constant reads the same in every trace. -/
theorem ch_reported_const {prog : Prog} {T T' : List TEv} {p : Alt} (hc : p.ref.isConst = true)
    (h : Alt.Reported prog T p) : Alt.Reported prog T' p := by
  obtain ⟨v, hv, hrep⟩ := h
  refine ⟨v, ?_, hrep⟩
  unfold Prog.evalAlt at hv ⊢
  rw [prog.evalP_const hc] at hv ⊢
  exact hv

/-- A load of a pointer variable that is not followed reads a value from outside. -/
theorem ch_evalP_unfollowed {prog : Prog} (hfu : prog.fu = false) (b i : Nat) :
    ∀ (T : List TEv) {v : PV}, prog.evalP T (.load b i) = some v → v = .unknown
  | [], _, h => by simp [Prog.evalP] at h
  | t :: T, _, h => by
    cases t with
    | loadU x y =>
      by_cases hxy : x = b ∧ y = i
      · obtain ⟨rfl, rfl⟩ := hxy
        simp [Prog.evalP, hfu] at h
        exact h.symm
      · exact ch_evalP_unfollowed hfu b i T (by simpa [Prog.evalP, hxy] using h)
    | _ => exact ch_evalP_unfollowed hfu b i T (by simpa [Prog.evalP] using h)

theorem ch_evalS_unfollowed {prog : Prog} (hfs : prog.fs = false) (b i : Nat) :
    ∀ (T : List TEv) {w : SV}, prog.evalS T (.load b i) = some w → w = .unknown
  | [], _, h => by simp [Prog.evalS] at h
  | t :: T, _, h => by
    cases t with
    | loadS x y =>
      by_cases hxy : x = b ∧ y = i
      · obtain ⟨rfl, rfl⟩ := hxy
        simp [Prog.evalS, hfs] at h
        exact h.symm
      · exact ch_evalS_unfollowed hfs b i T (by simpa [Prog.evalS, hxy] using h)
    | _ => exact ch_evalS_unfollowed hfs b i T (by simpa [Prog.evalS] using h)

/-- A pointer that is a load has no flag. -/
theorem ch_flag_load {p : Alt} (hfl : p.flag = true → p.ref.isLoad = false) {b i : Nat}
    (hr : p.ref = .load b i) : p.flag = false := by
  cases h : p.flag
  · rfl
  · have := hfl h
    rw [hr] at this
    simp [PRef.isLoad] at this

/-- A pointer that a run reports is never a load of a variable that is not followed. -/
theorem ch_fu {prog : Prog} {T : List TEv} {p : Alt} (hck : p.check = .absent)
    (hfl : p.flag = true → p.ref.isLoad = false) (hr : Alt.Reported prog T p) :
    ∀ b i, p.ref = .load b i → prog.fu = true := by
  intro b i hpr
  obtain ⟨v, hv, hrep⟩ := ch_reported_plain hck (ch_flag_load hfl hpr) hr
  cases hfu : prog.fu
  · rw [hpr] at hv
    rw [ch_evalP_unfollowed hfu b i _ hv] at hrep
    simp [PV.reportable] at hrep
  · rfl

/-- A second result that a run reads as the bad constant is never a load of a variable that is
not followed. -/
theorem ch_fs {prog : Prog} {T : List TEv} {g : SRef} (hg : prog.evalS T g = some .bad) :
    ∀ b i, g = .load b i → prog.fs = true := by
  intro b i hgl
  cases hfs : prog.fs
  · rw [hgl] at hg
    have := ch_evalS_unfollowed hfs b i _ hg
    simp at this
  · rfl

/-! ## A pair with no φ-node -/

/-- A value is judged at least two levels deep. -/
theorem ch_wholeFuel (prog : Prog) : ∃ f, prog.wholeFuel = f + 1 + 1 := by
  unfold Prog.wholeFuel
  have : 2 * 2 ≤ (prog.n + 2) * (prog.size + 2) := Nat.mul_le_mul (by omega) (by omega)
  exact ⟨(prog.n + 2) * (prog.size + 2) - 2, by omega⟩

/-- A constant pointer, with a check, that brings a nil the rule reports is judged nil. -/
theorem ch_isP_const {prog : Prog} {F : Nat} (hF : 0 < F) {vis : List Nat} {lv : List Pos}
    {op : PRef}
    {chk : Check} {v : PV} (hc : op.isConst = true) (hval : op.constVal.bind chk.apply = some v)
    (hrep : v.reportable = true) : prog.isP F vis lv op chk = true := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
  cases chk <;> cases op <;> simp [PRef.isConst] at hc <;>
    simp [PRef.constVal, Check.apply] at hval <;> (try subst hval) <;>
    simp_all [Prog.isP, PV.reportable]

/-- A constant second result that is the bad constant is judged bad. -/
theorem ch_isS_const {prog : Prog} {F : Nat} (hF : 0 < F) {vis : List Nat} {lv : List Pos}
    {sop : SRef} (hval : sop.constVal = some .bad) : prog.isS F vis lv sop = true := by
  obtain ⟨f, rfl⟩ : ∃ f, F = f + 1 := ⟨F - 1, by omega⟩
  cases sop <;> simp_all [SRef.constVal, Prog.isS]

/-- A pointer with no φ-node that a run reports is judged nil whole. -/
theorem ch_badP {prog : Prog} (hf : prog.WfFacts) {path : List Visit} (hv : Valid prog path)
    {p : Alt} (hpl : p.ref.Placed prog (here path)) (hfl : p.flag = true → p.ref.isLoad = false)
    (hck : p.check = .absent) (hnp : ∀ z, p.ref ≠ .phi z)
    (hr : Alt.Reported prog (prog.trace path) p) : prog.badP p = true := by
  obtain ⟨f, hw⟩ := ch_wholeFuel prog
  unfold Prog.badP
  rw [hw]
  generalize hF : f + 1 = F
  have hF0 : 0 < F := by omega
  cases hpr : p.ref with
  | nilC => simp [Prog.isP]
  | lit =>
    exfalso
    obtain ⟨v, hv1, hrep⟩ := hr
    rw [hpr, hck] at hv1
    cases hfl' : p.flag <;>
      simp [Prog.evalAlt, Prog.evalP, Check.apply, hfl'] at hv1 <;>
      (subst hv1; simp [PV.reportable] at hrep)
  | out =>
    cases hfl' : p.flag
    · exfalso
      obtain ⟨v, hv1, hrep⟩ := ch_reported_plain hck hfl' hr
      rw [hpr] at hv1
      simp [Prog.evalP] at hv1
      subst hv1
      simp [PV.reportable] at hrep
    · simp [PRef.mayBeNil]
  | phi z => exact absurd hpr (hnp z)
  | load b i =>
    have hfl' := ch_flag_load hfl hpr
    have hfu := ch_fu hck hfl hr b i hpr
    obtain ⟨v, hv1, hrep⟩ := ch_reported_plain hck hfl' hr
    rw [hpr] at hv1 hpl
    obtain ⟨hev, hdom⟩ := hpl
    obtain ⟨d, hd, op, chk, hsd, hc, hval⟩ :=
      prog.load_value_u hf hv (by simpa [Prog.eventAt] using hev) hdom hfu hv1
    simp only [Prog.isP, List.not_mem_nil, if_false, hfu, Bool.true_and, Bool.or_eq_true,
      List.any_eq_true]
    left
    exact ⟨d, hd, by rw [hsd]; exact ch_isP_const hF0 hc hval hrep⟩

/-- A second result with no φ-node that a run reads as the bad constant is judged bad whole. -/
theorem ch_badS {prog : Prog} (hf : prog.WfFacts) {path : List Visit} (hv : Valid prog path)
    {g : SRef} (hpl : g.Placed prog (here path)) (hng : ∀ z, g ≠ .phi z)
    (hg : prog.evalS (prog.trace path) g = some .bad) : prog.badS g = true := by
  obtain ⟨f, hw⟩ := ch_wholeFuel prog
  unfold Prog.badS
  rw [hw]
  generalize hF : f + 1 = F
  have hF0 : 0 < F := by omega
  cases hgr : g with
  | bad => simp [Prog.isS]
  | good =>
    rw [hgr, prog.evalS_const rfl] at hg
    simp [SRef.constVal] at hg
  | out =>
    rw [hgr, prog.evalS_const rfl] at hg
    simp [SRef.constVal] at hg
  | phi z => exact absurd hgr (hng z)
  | load b i =>
    have hfs := ch_fs hg b i hgr
    rw [hgr] at hg hpl
    obtain ⟨hev, hdom⟩ := hpl
    obtain ⟨d, hd, sop, hsd, -, hval⟩ :=
      prog.load_value_s hf hv (by simpa [Prog.eventAt] using hev) hdom hfs hg
    simp only [Prog.isS, List.not_mem_nil, if_false, hfs, Bool.true_and, List.any_eq_true]
    exact ⟨d, hd, by rw [hsd]; exact ch_isS_const hF0 hval⟩

/-- The judge of two stores of constants that bring a nil the rule reports and the bad constant
says so. -/
theorem ch_jv {prog : Prog} {pd gd : Pos} {op : PRef} {chk : Check} {sop : SRef} {v : PV}
    (hsu : prog.storedU pd = some (op, chk)) (hss : prog.storedS gd = some sop)
    (hc : op.isConst = true) (hval : op.constVal.bind chk.apply = some v)
    (hrep : v.reportable = true) (hsv : sop.constVal = some .bad) : prog.jv false pd gd = true := by
  unfold Prog.jv
  rw [hsu, hss]
  have hsop : sop = .bad := by cases sop <;> simp_all [SRef.constVal]
  subst hsop
  obtain ⟨f, hw⟩ := ch_wholeFuel prog
  cases chk <;> cases op <;> simp [PRef.isConst] at hc <;>
    simp [PRef.constVal, Check.apply] at hval <;> (try subst hval) <;>
    simp_all [PV.reportable, pairGo, Alt.settle, Prog.pairBlock, blockOf, Prog.followedP,
      Prog.followedS, Prog.badP, Prog.badS, Prog.isP, Prog.isS]

/-- **A pair with no φ-node that a run returns is judged so.** Two loads of followed
variables are walked back to the stores the run reads. Anything else is judged whole. -/
theorem ch_leaf {prog : Prog} (hf : prog.WfFacts) {path : List Visit} (hv : Valid prog path)
    {p : Alt} {g : SRef} (hinv : Inv prog (here path) p g) (hck : p.check = .absent)
    (hb : blockOf p g = none) (hr : Alt.Reported prog (prog.trace path) p)
    (hg : prog.evalS (prog.trace path) g = some .bad) : prog.Leaf p g := by
  obtain ⟨hng, hnp⟩ := blockOf_none hb
  unfold Prog.Leaf
  split
  · rename_i pl gl hpf hgf
    obtain ⟨hpr, hfu⟩ := prog.followedP_load hpf
    obtain ⟨hgr, hfs⟩ := prog.followedS_load hgf
    have hfl := ch_flag_load hinv.flag hpr
    obtain ⟨v, hv1, hrep⟩ := ch_reported_plain hck hfl hr
    have hpl := hinv.placedP
    have hgl := hinv.placedS
    rw [hpr] at hv1 hpl
    rw [hgr] at hg hgl
    obtain ⟨pd, gd, hps, op, chk, sop, hsu, hss, hc, -, hval, hsv⟩ :=
      prog.pair_value hf hv (by simpa [Prog.eventAt] using hpl.1)
        (by simpa [Prog.eventAt] using hgl.1) hpl.2 hgl.2 hfu hfs hv1 hg
    rw [hfl]
    exact ⟨pd, gd, hps, ch_jv hsu hss hc hval hrep hsv⟩
  · exact ⟨ch_badP hf hv hinv.placedP hinv.flag hck hnp hr, ch_badS hf hv hinv.placedS hng hg⟩

/-! ## The latest visit of the φ-node's block -/

/-- A φ-node of the pointer that a run reads was read at the run's latest visit of its block. -/
theorem ch_visit_P {prog : Prog} {z : Nat} {w : PV} :
    ∀ (path : List Visit), prog.evalP (prog.trace path) (.phi z) = some w →
      ∃ ext k rest, path = ext ++ ⟨z, k⟩ :: rest ∧ ∀ x ∈ ext, x.blk ≠ z
  | [], h => by
    have h0 := prog.evalP_phi_skip (z := z) (prog.blockTrace 0) []
      (fun e he k => prog.blockTrace_not_enter 0 e he z k)
    rw [List.append_nil] at h0
    rw [Prog.trace_nil, h0] at h
    simp [Prog.evalP] at h
  | v :: rest, h => by
    rw [Prog.evalP_trace_phi] at h
    by_cases hb : v.blk = z
    · refine ⟨[], v.k, rest, ?_, by simp⟩
      obtain ⟨b, k⟩ := v
      simp only at hb
      subst hb
      rfl
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨ext, k, rest', hp, hne⟩ := ch_visit_P rest h
      refine ⟨v :: ext, k, rest', by simp [hp], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hne x hx

theorem ch_visit_S {prog : Prog} {z : Nat} {w : SV} :
    ∀ (path : List Visit), prog.evalS (prog.trace path) (.phi z) = some w →
      ∃ ext k rest, path = ext ++ ⟨z, k⟩ :: rest ∧ ∀ x ∈ ext, x.blk ≠ z
  | [], h => by
    have h0 := prog.evalS_phi_skip (z := z) (prog.blockTrace 0) []
      (fun e he k => prog.blockTrace_not_enter 0 e he z k)
    rw [List.append_nil] at h0
    rw [Prog.trace_nil, h0] at h
    simp [Prog.evalS] at h
  | v :: rest, h => by
    rw [Prog.evalS_trace_phi] at h
    by_cases hb : v.blk = z
    · refine ⟨[], v.k, rest, ?_, by simp⟩
      obtain ⟨b, k⟩ := v
      simp only at hb
      subst hb
      rfl
    · simp only [hb, ↓reduceIte] at h
      obtain ⟨ext, k, rest', hp, hne⟩ := ch_visit_S rest h
      refine ⟨v :: ext, k, rest', by simp [hp], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hne x hx

/-- After its latest visit of `blk`, a run visits only blocks that `blk` dominates, when `blk`
dominates the block the run ends in. -/
theorem ch_ext_dom {prog : Prog} {blk k : Nat} {ext rest : List Visit}
    (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest)) (hne : ∀ w ∈ ext, w.blk ≠ blk)
    (hdom : prog.Dom blk (here (ext ++ ⟨blk, k⟩ :: rest))) : ∀ w ∈ ext, prog.Dom blk w.blk := by
  intro w hw ns hW
  refine Classical.byContradiction fun hn => ?_
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hw
  obtain ⟨ns', rfl⟩ := hW.head
  have hwalk := Prog.valid_walk hv
  have hsplit : Prog.blocksOf ((A ++ w :: B) ++ ⟨blk, k⟩ :: rest) =
      A.map Visit.blk ++ w.blk :: Prog.blocksOf (B ++ ⟨blk, k⟩ :: rest) := by
    rw [List.append_assoc, Prog.blocksOf_append, List.cons_append]
    rfl
  rw [hsplit] at hwalk
  have := hdom _ (hwalk.replace _ _ _ ns' rfl hW)
  simp only [List.mem_append, List.mem_map, List.mem_cons] at this
  rcases this with ⟨x, hx, hxb⟩ | hb | hb
  · exact hne x (List.mem_append_left _ hx) hxb
  · exact hne w (List.mem_append_right _ (List.mem_cons_self ..)) hb.symm
  · exact hn (List.mem_cons_of_mem _ hb)

/-! ## One step back along the run -/

/-- **The pointer read along the latest visit of `blk`.** Some alternative of the step along the
edge of that visit is reported where the run stood before the visit. -/
theorem ch_stepP {prog : Prog} (hf : prog.WfFacts) {blk k : Nat} {e : Edge}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) (hek : (prog.edges blk)[k]? = some e)
    (hdom : prog.Dom blk (here (ext ++ ⟨blk, k⟩ :: rest))) {p : Alt} (hck : p.check = .absent)
    (hpl : p.ref.Placed prog (here (ext ++ ⟨blk, k⟩ :: rest)))
    (hfl : p.flag = true → p.ref.isLoad = false) (hp : p.ref = .phi blk ∨ ∀ z, p.ref ≠ .phi z)
    (hr : Alt.Reported prog (prog.trace (ext ++ ⟨blk, k⟩ :: rest)) p) :
    ∃ pa ∈ prog.stepP blk k p, Alt.Reported prog (prog.trace rest) pa := by
  rcases hp with hp | hnp
  · refine ⟨_, by rw [prog.stepP_phi hp hek]; exact List.mem_singleton_self _, ?_⟩
    obtain ⟨v, hv1, hrep⟩ := hr
    refine ⟨v, ?_, hrep⟩
    unfold Prog.evalAlt at hv1 ⊢
    rw [hp, hck, bind_absent, evalP_lift_phi hek ext rest hne] at hv1
    exact hv1
  · cases hpr : p.ref with
    | phi z => exact absurd hpr (hnp z)
    | nilC | lit | out =>
      all_goals
        refine ⟨p, by rw [prog.stepP_const (by rw [hpr]; rfl)]; exact List.mem_singleton_self _, ?_⟩
        exact ch_reported_const (by rw [hpr]; rfl) hr
    | load b i =>
      have hfu := ch_fu hck hfl hr b i hpr
      have hfl' := ch_flag_load hfl hpr
      obtain ⟨v, hv1, hrep⟩ := ch_reported_plain hck hfl' hr
      rw [hpr] at hv1 hpl
      by_cases hcond : prog.dominates blk b = true
      · have hdomBlk := (prog.dominates_iff hf.pos blk b).mp hcond
        obtain ⟨d, hd, op, chk, hsd, hc, hval⟩ := prog.load_value_edge_u hf hv hne
          (by simpa [Prog.eventAt] using hpl.1) hpl.2 hdomBlk hfu hv1
        refine ⟨{ ref := op, check := chk, flag := p.flag }, ?_, ?_⟩
        · simp only [Prog.stepP, hpr, hfu, hcond, Bool.and_self, ite_true, List.mem_filterMap]
          exact ⟨d, hd, by rw [hsd]; rfl⟩
        · refine ⟨v, ?_, hrep⟩
          simp only [Prog.evalAlt, prog.evalP_const hc, hval, hfl', Bool.false_eq_true, ite_false,
            Option.bind_some]
      · have hnd : ¬ prog.Dom blk b := fun h => hcond ((prog.dominates_iff hf.pos blk b).mpr h)
        have hbb : b ≠ blk := by
          rintro rfl
          exact hcond (by simp [Prog.dominates])
        have hext : ∀ w ∈ ext, w.blk ≠ b := fun w hw hwb =>
          hnd (hwb ▸ ch_ext_dom hv hne hdom w hw)
        refine ⟨p, by rw [prog.stepP_keep hpr (fun h => hcond h.2)]; exact List.mem_singleton_self _, ?_⟩
        refine ⟨v, ?_, hrep⟩
        unfold Prog.evalAlt
        rw [hpr, hck, bind_absent, hfl', ← evalP_lift_load hbb ext rest hext, hv1]
        rfl

/-- **The second result read along the latest visit of `blk`.** Some alternative of the step
along the edge of that visit is the bad constant where the run stood before the visit. -/
theorem ch_stepS {prog : Prog} (hf : prog.WfFacts) {blk k : Nat} {e : Edge}
    {ext rest : List Visit} (hv : Valid prog (ext ++ ⟨blk, k⟩ :: rest))
    (hne : ∀ w ∈ ext, w.blk ≠ blk) (hek : (prog.edges blk)[k]? = some e)
    (hdom : prog.Dom blk (here (ext ++ ⟨blk, k⟩ :: rest))) {g : SRef}
    (hpl : g.Placed prog (here (ext ++ ⟨blk, k⟩ :: rest))) (hgp : g = .phi blk ∨ ∀ z, g ≠ .phi z)
    (hg : prog.evalS (prog.trace (ext ++ ⟨blk, k⟩ :: rest)) g = some .bad) :
    ∃ ga ∈ prog.stepS blk k g, prog.evalS (prog.trace rest) ga = some .bad := by
  rcases hgp with hgp | hng
  · refine ⟨e.sop, by rw [prog.stepS_phi hgp hek]; exact List.mem_singleton_self _, ?_⟩
    rw [hgp, evalS_lift_phi hek ext rest hne] at hg
    exact hg
  · cases hgr : g with
    | phi z => exact absurd hgr (hng z)
    | bad | good | out =>
      all_goals
        subst hgr
        refine ⟨_, by rw [prog.stepS_const rfl]; exact List.mem_singleton_self _, ?_⟩
        rw [prog.evalS_const rfl] at hg ⊢
        exact hg
    | load b i =>
      have hfs := ch_fs hg b i hgr
      rw [hgr] at hg hpl
      by_cases hcond : prog.dominates blk b = true
      · have hdomBlk := (prog.dominates_iff hf.pos blk b).mp hcond
        obtain ⟨d, hd, sop, hsd, hc, hval⟩ := prog.load_value_edge_s hf hv hne
          (by simpa [Prog.eventAt] using hpl.1) hpl.2 hdomBlk hfs hg
        refine ⟨sop, ?_, ?_⟩
        · simp only [Prog.stepS, hfs, hcond, Bool.and_self, ite_true, List.mem_filterMap]
          exact ⟨d, hd, hsd⟩
        · rw [prog.evalS_const hc, hval]
      · have hnd : ¬ prog.Dom blk b := fun h => hcond ((prog.dominates_iff hf.pos blk b).mpr h)
        have hbb : b ≠ blk := by
          rintro rfl
          exact hcond (by simp [Prog.dominates])
        have hext : ∀ w ∈ ext, w.blk ≠ b := fun w hw hwb =>
          hnd (hwb ▸ ch_ext_dom hv hne hdom w hw)
        refine ⟨.load b i, by rw [prog.stepS_keep (fun h => hcond h.2)]; exact List.mem_singleton_self _, ?_⟩
        rw [← evalS_lift_load hbb ext rest hext]
        exact hg

/-! ## The run, by induction -/

/-- `reaches_of_run` for runs shorter than `n`. -/
theorem ch_reaches {prog : Prog} (hf : prog.WfFacts) :
    ∀ (n : Nat) (path : List Visit), path.length < n → ∀ (p0 : Alt) (g : SRef),
      Valid prog path → Inv prog (here path) p0 g →
      Alt.Reported prog (prog.trace path) p0 → prog.evalS (prog.trace path) g = some .bad →
      Reaches prog p0 g := by
  intro n
  induction n with
  | zero => intro path h; exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    intro path hlen p0 g hv hinv hr hg
    obtain ⟨p, hs, hrp⟩ := ch_settle_of_run hr
    have hck : p.check = .absent := settle_absent hs
    have hinv' : Inv prog (here path) p g := inv_settle hinv hs
    cases hb : blockOf p g with
    | none =>
      exact .done hs (prog.pairBlock_coh hinv'.coh ▸ hb) (ch_leaf hf hv hinv' hck hb hrp hg)
    | some blk =>
      have hdom := hinv'.dom_blk hb
      obtain ⟨hp, hgp, hone⟩ := blockOf_cases hb hinv'.coh
      have hvisit : ∃ ext k rest, path = ext ++ ⟨blk, k⟩ :: rest ∧ ∀ x ∈ ext, x.blk ≠ blk := by
        rcases hone with h | h
        · obtain ⟨v, hv1, -⟩ := hrp
          unfold Prog.evalAlt at hv1
          rw [h] at hv1
          cases hw : prog.evalP (prog.trace path) (.phi blk) with
          | none => simp [hw] at hv1
          | some w => exact ch_visit_P path hw
        · rw [h] at hg
          exact ch_visit_S path hg
      obtain ⟨ext, k, rest, rfl, hne⟩ := hvisit
      obtain ⟨e, hek, hpred, hvr⟩ : ∃ e, (prog.edges blk)[k]? = some e ∧ e.pred = here rest ∧
          Valid prog rest := by
        cases Prog.valid_suffix ext hv with
        | cons hvr hex =>
          obtain ⟨e, hek, hpred⟩ := hex
          exact ⟨e, hek, hpred, hvr⟩
      have hklt : k < (prog.edges blk).length := (List.getElem?_eq_some_iff.mp hek).1
      obtain ⟨pa, hpa, hrpa⟩ :=
        ch_stepP hf hv hne hek hdom hck hinv'.placedP hinv'.flag hp hrp
      obtain ⟨ga, hga, hgga⟩ := ch_stepS hf hv hne hek hdom hinv'.placedS hgp hg
      have hinva := inv_step hf hinv' hb hek (ch_fu hck hinv'.flag hrp) (ch_fs hg) hpa hga
      rw [hpred] at hinva
      have hlen' : rest.length < n := by
        simp only [List.length_append, List.length_cons] at hlen
        omega
      exact .step hs (prog.pairBlock_coh hinv'.coh ▸ hb) hklt hpa hga
        (ih rest hlen' pa ga hvr hinva hrpa hgga)

/-- **A run that returns the pair is a chain of the rule's steps.** -/
theorem reaches_of_run {prog : Prog} (hf : prog.WfFacts) :
    ∀ (path : List Visit) (p0 : Alt) (g : SRef), Valid prog path → Inv prog (here path) p0 g →
      Alt.Reported prog (prog.trace path) p0 → prog.evalS (prog.trace path) g = some .bad →
      Reaches prog p0 g := by
  intro path
  exact ch_reaches hf _ path (Nat.lt_succ_self _)

end Molint.Memory
