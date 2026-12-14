import Molint.Memory.TwoLoadRun

/-!
# Two loads, walked back to the stores they read

`pairStores` pairs a load of the pointer with a load of the second result along each
path back to the stores they read. This is its soundness, given the soundness of
`pairGo` at the pairs of the two stored values.

The proof has three parts:

* `Prog.pairStores_cases`: a walk that returns true is one of the two orders, and the
  order it walks is the one `pairLoadBefore` does not skip, so the earlier load comes
  first on every path to the later one (`Prog.order_of_not_before`);
* `Prog.walkFrom_found` (TwoLoadWalk.lean) and `Prog.walk_run` (TwoLoadRun.lean): the
  walk found a pair of stores along a path of blocks, and a run follows that path, then
  goes on to the block where the pair is read, and in its trace each load reads the
  store the walk found;
* every store is a constant (`Prog.WfFacts.consts`), so the pair `judge` was handed is
  a pair of constants, whose values are the same in every trace (`sat_of_reads`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The loads of the pair -/

theorem Prog.followedP_load {prog : Prog} {r : PRef} {pl : Pos} (h : prog.followedP r = some pl) :
    r = .load pl.blk pl.idx ∧ prog.fu = true := by
  cases r with
  | load b i =>
    simp only [Prog.followedP] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  | _ => cases h

/-- As `Prog.followedP_load`, for the second result. -/
theorem Prog.followedS_load {prog : Prog} {r : SRef} {gl : Pos} (h : prog.followedS r = some gl) :
    r = .load gl.blk gl.idx ∧ prog.fs = true := by
  cases r with
  | load b i =>
    simp only [Prog.followedS] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · cases h
  | _ => cases h

/-- **The order `pairLoadBefore` leaves.** Where `ll` does not come before `el`, and both
blocks dominate `c`, `el` comes before `ll` on every path to `ll`: earlier in one block, or
in a block that dominates `ll`'s. -/
theorem Prog.order_of_not_before {prog : Prog} (hf : prog.WfFacts) {ll el : Pos} {ell eel : Event}
    (hll : (prog.events ll.blk)[ll.idx]? = some ell) (hel : (prog.events el.blk)[el.idx]? = some eel)
    (hne : ell ≠ eel) {c : Nat} (hc : c < prog.n) (hlc : prog.Dom ll.blk c) (hec : prog.Dom el.blk c)
    (h : prog.loadBefore ll el = false) :
    (el.blk = ll.blk ∧ el.idx < ll.idx) ∨ (el.blk ≠ ll.blk ∧ prog.Dom el.blk ll.blk) := by
  unfold Prog.loadBefore at h
  split at h
  · rename_i hb
    refine .inl ⟨hb.symm, ?_⟩
    have hni : ¬ ll.idx < el.idx := by simpa using h
    have hi : ll.idx ≠ el.idx := by
      intro hi
      rw [hb, hi, hel] at hll
      exact hne (Option.some.inj hll).symm
    omega
  · rename_i hb
    refine .inr ⟨Ne.symm hb, ?_⟩
    have hnd : ¬ prog.Dom ll.blk el.blk := fun hd => by
      rw [(prog.dominates_iff hf.pos _ _).mpr hd] at h
      cases h
    obtain ⟨ns, hw⟩ := hf.reach c hc
    rcases Prog.Dom.chain hlc hec hw with hd | hd
    · exact absurd hd hnd
    · exact hd

/-- `pairStores` returns true only through one of its two walks, and only through a walk
that `pairLoadBefore` does not skip. -/
theorem Prog.pairStores_cases (prog : Prog) {J : List Key → Bool → Pos → Pos → Bool × List Key}
    {pl gl : Pos} {ks : List Key} (h : (prog.pairStores J pl gl ks).1 = true) :
    (prog.loadBefore pl gl = false ∧ ∃ ks', (prog.storesFrom .u .s pl gl J ks').1 = true) ∨
      (prog.loadBefore gl pl = false ∧
        ∃ ks', (prog.storesFrom .s .u gl pl (fun ks o gd pd => J ks o pd gd) ks').1 = true) := by
  unfold Prog.pairStores at h
  dsimp only at h
  cases h1 : prog.loadBefore pl gl
  · by_cases hr : (prog.storesFrom .u .s pl gl J ks).1 = true
    · exact .inl ⟨rfl, ks, hr⟩
    · simp only [h1, Bool.not_false, ite_true, hr, Bool.false_eq_true, ite_false] at h
      cases h2 : prog.loadBefore gl pl
      · simp only [h2, Bool.not_false, ite_true] at h
        exact .inr ⟨rfl, _, h⟩
      · simp [h2] at h
  · simp only [h1, Bool.not_true, Bool.false_eq_true, ite_false] at h
    cases h2 : prog.loadBefore gl pl
    · simp only [h2, Bool.not_false, ite_true] at h
      exact .inr ⟨rfl, _, h⟩
    · simp [h2] at h

/-- The walk of `pairStoresFrom` starts at the later load, having found nothing. -/
theorem Prog.storesFrom_found (prog : Prog) {la ea : Var} {ll el : Pos}
    {J : List Key → Bool → Pos → Pos → Bool × List Key} {ks : List Key}
    (h : (prog.storesFrom la ea ll el J ks).1 = true) :
    ∃ o ld ed ks', (J ks' o ld ed).1 = true ∧ prog.Found la ea el ld ed ⟨ll.blk, none, none, false⟩ ll.idx :=
  prog.walkFrom_found la ea el J _ _ _ _ _ h

/-! ## The stores are constants -/

theorem Prog.storedU_event {prog : Prog} {d : Pos} {op : PRef} {chk : Check}
    (h : prog.storedU d = some (op, chk)) :
    ∃ e, (prog.events d.blk)[d.idx]? = some e ∧ e.intoU = some (op, chk) := by
  unfold Prog.storedU Prog.eventAt at h
  cases he : (prog.events d.blk)[d.idx]? with
  | none => rw [he] at h; cases h
  | some e => rw [he] at h; exact ⟨e, rfl, h⟩

/-- As `Prog.storedU_event`, for the second result. -/
theorem Prog.storedS_event {prog : Prog} {d : Pos} {sop : SRef} (h : prog.storedS d = some sop) :
    ∃ e, (prog.events d.blk)[d.idx]? = some e ∧ e.intoS = some sop := by
  unfold Prog.storedS Prog.eventAt at h
  cases he : (prog.events d.blk)[d.idx]? with
  | none => rw [he] at h; cases h
  | some e => rw [he] at h; exact ⟨e, rfl, h⟩

/-- What a store of the pointer brings, read in a trace: its constant, through its check. -/
theorem Event.valU_toT {e : Event} {op : PRef} {chk : Check} (h : e.intoU = some (op, chk)) (b i : Nat) :
    (e.toT b i).valU = op.constVal.bind chk.apply := by
  cases e <;> simp [Event.intoU] at h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

/-- What a store of the second result brings, read in a trace: its constant. -/
theorem Event.valS_toT {e : Event} {sop : SRef} (h : e.intoS = some sop) (b i : Nat) :
    (e.toT b i).valS = sop.constVal := by
  cases e with
  | allocS z => cases z <;> simp [Event.intoS] at h <;> subst h <;> rfl
  | storeS op => simp [Event.intoS] at h; subst h; rfl
  | _ => simp [Event.intoS] at h

/-- A store of the pointer stores a constant, with a check that is not dead. -/
theorem Prog.storedU_const {prog : Prog} (hf : prog.WfFacts) {d : Pos} {op : PRef} {chk : Check}
    (h : prog.storedU d = some (op, chk)) : op.isConst = true ∧ op.deadFree chk = true := by
  obtain ⟨e, he, hi⟩ := prog.storedU_event h
  have hc := hf.consts _ _ _ he
  cases e <;> simp [Event.intoU] at hi
  · obtain ⟨rfl, rfl⟩ := hi; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := hi
    exact ⟨by simpa [Event.toT, TEv.constOk] using hc, hf.storeDead _ _ _ _ he⟩

/-- A store of the second result stores a constant. -/
theorem Prog.storedS_const {prog : Prog} (hf : prog.WfFacts) {d : Pos} {sop : SRef}
    (h : prog.storedS d = some sop) : sop.isConst = true := by
  obtain ⟨e, he, hi⟩ := prog.storedS_event h
  have hc := hf.consts _ _ _ he
  cases e with
  | allocS z => cases z <;> simp [Event.intoS] at hi <;> subst hi <;> rfl
  | storeS op => simp [Event.intoS] at hi; subst hi; simpa [Event.toT, TEv.constOk] using hc
  | _ => simp [Event.intoS] at hi

/-- A pair of constants is a pair the proof may judge, at any block. -/
theorem Prog.inv_const {prog : Prog} {c : Nat} (hc : c < prog.n) {op : PRef} {chk : Check}
    {flag : Bool} {sop : SRef} (hop : op.isConst = true) (hd : op.deadFree chk = true)
    (hsop : sop.isConst = true) : Inv prog c { ref := op, check := chk, flag := flag } sop where
  lt := hc
  placedP := by cases op <;> simp_all [PRef.isConst, PRef.Placed]
  placedS := by cases sop <;> simp_all [SRef.isConst, SRef.Placed]
  coh := by cases op <;> simp_all [PRef.isConst, PRef.coh]
  dead := hd
  flag := fun _ => by cases op <;> simp_all [PRef.isConst, PRef.isLoad]

/-- The judge of `pairGo` said true: both stores are there, and `pairGo` holds of their values,
with `later` or with it false. -/
theorem judge_true {prog : Prog} {later : Bool} {fuel : Nat} {flag : Bool} {ks : List Key}
    {one : Bool} {pd gd : Pos}
    (h : (match prog.storedU pd, prog.storedS gd with
        | some (op, chk), some sop =>
          if later && !one then
            ((pairGo prog false fuel [] { ref := op, check := chk, flag := flag } sop).1, ks)
          else pairGo prog later fuel ks { ref := op, check := chk, flag := flag } sop
        | _, _ => (false, ks)).1 = true) :
    ∃ op chk sop, prog.storedU pd = some (op, chk) ∧ prog.storedS gd = some sop ∧
      ∃ later' ks', (pairGo prog later' fuel ks' { ref := op, check := chk, flag := flag } sop).1 = true := by
  revert h
  cases prog.storedU pd with
  | none => simp
  | some x =>
    obtain ⟨op, chk⟩ := x
    cases prog.storedS gd with
    | none => simp
    | some sop =>
      intro h
      dsimp only at h
      split at h
      · exact ⟨op, chk, sop, rfl, rfl, false, [], h⟩
      · exact ⟨op, chk, sop, rfl, rfl, later, ks, h⟩

/-! ## The values the loads read -/

/-- **The pair holds where the loads read the stores of a pair that holds.** A run to `c`
whose trace has the pointer's load read `pd` and the second result's load read `gd` holds
the pair, when the pair of the constants that `pd` and `gd` store holds somewhere. -/
theorem sat_of_reads {prog : Prog} (hf : prog.WfFacts) {c : Nat} {p : Alt} (hck : p.check = .absent)
    {b i gb gi : Nat} (hp : p.ref = .load b i) (hfu : prog.fu = true) (hfs : prog.fs = true)
    {path : List Visit} (hv : Valid prog path) (hh : here path = c) {pd gd : Pos}
    (hrU : prog.ReadsAt .u (TEv.loadU b i) (prog.trace path) pd)
    (hrS : prog.ReadsAt .s (TEv.loadS gb gi) (prog.trace path) gd)
    {op : PRef} {chk : Check} {sop : SRef} (hU : prog.storedU pd = some (op, chk))
    (hS : prog.storedS gd = some sop) {c' : Nat}
    (hsat : Sat prog c' { ref := op, check := chk, flag := p.flag } sop) :
    Sat prog c p (.load gb gi) := by
  obtain ⟨path', -, -, ⟨v, hval, hrep⟩, hbad⟩ := hsat
  obtain ⟨e, he, hie⟩ := prog.storedU_event hU
  obtain ⟨e', he', hie'⟩ := prog.storedS_event hS
  have hT := prog.trace_constOk hf.consts path
  refine ⟨path, hv, hh, ⟨v, ?_, hrep⟩, ?_⟩
  · unfold Prog.evalAlt at hval ⊢
    rw [prog.evalP_const (prog.storedU_const hf hU).1] at hval
    rw [hp, hck, prog.evalP_of_readsAt hT hfu hrU (prog.evT_of he), Event.valU_toT hie, bind_absent]
    exact hval
  · rw [prog.evalS_const (prog.storedS_const hf hS)] at hbad
    rw [prog.evalS_of_readsAt hT hfs hrS (prog.evT_of he'), Event.valS_toT hie']
    exact hbad

/-! ## The soundness of `pairStores` -/

theorem pairStores_sound {prog : Prog} (hf : prog.WfFacts) (later : Bool) (fuel : Nat)
    (ih : ∀ (later' : Bool) (seen : List Key) (p' : Alt) (g' : SRef) (c' : Nat), Inv prog c' p' g' →
      (pairGo prog later' fuel seen p' g').1 = true → Sat prog c' p' g')
    {c : Nat} {p : Alt} {g : SRef} (hpos : Inv prog c p g) (hck : p.check = .absent)
    {pl gl : Pos} (hpl : prog.followedP p.ref = some pl) (hgl : prog.followedS g = some gl)
    (seen : List Key)
    (h : (prog.pairStores (fun seen one pd gd =>
        match prog.storedU pd, prog.storedS gd with
        | some (op, chk), some sop =>
          if later && !one then
            ((pairGo prog false fuel [] { ref := op, check := chk, flag := p.flag } sop).1, seen)
          else pairGo prog later fuel seen { ref := op, check := chk, flag := p.flag } sop
        | _, _ => (false, seen)) pl gl seen).1 = true) :
    Sat prog c p g := by
  obtain ⟨hpref, hfu⟩ := Prog.followedP_load hpl
  obtain ⟨hgref, hfs⟩ := Prog.followedS_load hgl
  have hP := hpos.placedP
  have hG := hpos.placedS
  rw [hpref] at hP
  rw [hgref] at hG
  obtain ⟨hpe, hpd⟩ := hP
  obtain ⟨hge, hgd⟩ := hG
  have hpe' : (prog.events pl.blk)[pl.idx]? = some Var.u.loadE := hpe
  have hge' : (prog.events gl.blk)[gl.idx]? = some Var.s.loadE := hge
  have hc := hpos.lt
  /- The judged pair is a pair of constants, so `ih` says it holds. -/
  have hjudge : ∀ ks one pd gd, (match prog.storedU pd, prog.storedS gd with
        | some (op, chk), some sop =>
          if later && !one then
            ((pairGo prog false fuel [] { ref := op, check := chk, flag := p.flag } sop).1, ks)
          else pairGo prog later fuel ks { ref := op, check := chk, flag := p.flag } sop
        | _, _ => (false, ks)).1 = true →
      ∃ op chk sop, prog.storedU pd = some (op, chk) ∧ prog.storedS gd = some sop ∧
        Sat prog c { ref := op, check := chk, flag := p.flag } sop := by
    intro ks one pd gd hj
    obtain ⟨op, chk, sop, hU, hS, later', ks'', hgo⟩ := judge_true hj
    obtain ⟨hop, hdead⟩ := prog.storedU_const hf hU
    exact ⟨op, chk, sop, hU, hS,
      ih later' ks'' _ _ c (Prog.inv_const hc hop hdead (prog.storedS_const hf hS)) hgo⟩
  rw [hgref]
  rcases prog.pairStores_cases h with ⟨hb, ks, hw⟩ | ⟨hb, ks, hw⟩
  · /- The pointer's load is the later one. -/
    obtain ⟨o, ld, ed, ks', hj, hfd⟩ := prog.storesFrom_found hw
    obtain ⟨op, chk, sop, hU, hS, hsat⟩ := hjudge ks' o ld ed hj
    have horder := Prog.order_of_not_before hf hpe hge (by decide) hc hpd hgd hb
    obtain ⟨path, hv, hh, hrU, hrS⟩ := prog.walk_run hf (by decide) hpe' hge' horder hc hpd hfd
    exact sat_of_reads hf hck hpref hfu hfs hv hh hrU hrS hU hS hsat
  · /- The second result's load is the later one. -/
    obtain ⟨o, ld, ed, ks', hj, hfd⟩ := prog.storesFrom_found hw
    obtain ⟨op, chk, sop, hU, hS, hsat⟩ := hjudge ks' o ed ld hj
    have horder := Prog.order_of_not_before hf hge hpe (by decide) hc hgd hpd hb
    obtain ⟨path, hv, hh, hrS, hrU⟩ := prog.walk_run hf (by decide) hge' hpe' horder hc hgd hfd
    exact sat_of_reads hf hck hpref hfu hfs hv hh hrU hrS hU hS hsat

end Molint.Memory
