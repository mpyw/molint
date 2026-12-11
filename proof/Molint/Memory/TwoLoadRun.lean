import Molint.Memory.TwoLoadWalk

/-!
# The run that a walk of `pairStoresFrom` found

`Prog.walkFrom` scans each block back from an event, the latest event first,
and its state says what it still looks for: the last store into the later
load's variable `la`, and the last store into the earlier load's variable
`ea` before the earlier load `el`. `Prog.evBefore b end_` is the trace of the
same events in the same order, so the scan is a scan of a list of `TEv`.

`Prog.WantL` and `Prog.WantE` say what a state still looks for, as a property
of the trace a run left behind the point the walk stands at, and
`Prog.scan_want` says that the scan of one block keeps them. `Prog.found_run`
builds the run along a path that `Prog.Found` gives, and `Prog.walk_run`
goes on from the later load to the block where the pair is read, without
executing either load again. In the trace of that run, each load reads the
store the walk found (`Prog.ReadsAt`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Loads of a variable -/

/-- The load event of a variable. -/
def Var.loadE : Var → Event
  | .u => .loadU
  | .s => .loadS

/-- The trace event of a load of a variable at event `i` of block `b`. -/
def Var.loadT : Var → Nat → Nat → TEv
  | .u => .loadU
  | .s => .loadS

/-- A load event leaves its variable's load in the trace. -/
theorem Var.loadE_toT (v : Var) (b i : Nat) : v.loadE.toT b i = v.loadT b i := by
  cases v <;> rfl

/-- A load is no store. -/
theorem Var.loadT_stores (v w : Var) (b i : Nat) : (v.loadT b i).stores w = false := by
  cases v <;> rfl

/-- The entry of a block is no load. -/
theorem Var.enter_ne_loadT (v : Var) (b i z k : Nat) : TEv.enter z k ≠ v.loadT b i := by
  cases v <;> simp [Var.loadT]

/-- Loads of two variables are two trace events. -/
theorem Var.loadT_inj {v w : Var} {b i b' i' : Nat} (h : v.loadT b i = w.loadT b' i') : v = w := by
  cases v <;> cases w <;> simp_all [Var.loadT]

/-- An event of block `b` at index `i` whose trace is a load at `(b', i')` is at that position. -/
theorem Event.toT_eq_loadT {e : Event} {v : Var} {b i b' i' : Nat} (h : e.toT b i = v.loadT b' i') :
    b = b' ∧ i = i' := by
  cases e <;> cases v <;> simp_all [Event.toT, Var.loadT]

/-- A load is in no list whose loads all have a property it lacks. -/
theorem Var.loadT_not_mem {X : List TEv} {Q : Nat → Nat → Prop}
    (hX : ∀ t ∈ X, (∀ x y, t = TEv.loadU x y → Q x y) ∧ (∀ x y, t = TEv.loadS x y → Q x y))
    (v : Var) {b i : Nat} (hq : ¬ Q b i) : v.loadT b i ∉ X := by
  intro hm
  have := hX _ hm
  cases v
  · exact hq (this.1 b i rfl)
  · exact hq (this.2 b i rfl)

/-! ## What a load reads in a trace -/

/-- The trace event that the event at `d` leaves. -/
def Prog.evT (prog : Prog) (d : Pos) : Option TEv :=
  ((prog.events d.blk)[d.idx]?).map fun e => e.toT d.blk d.idx

/-- In the trace `T`, the latest execution `lt` of a load of `v` reads the store at `d`:
the first store into `v` behind it is `d`'s. -/
def Prog.ReadsAt (prog : Prog) (v : Var) (lt : TEv) (T : List TEv) (d : Pos) : Prop :=
  ∃ B T', T = B ++ lt :: T' ∧ lt ∉ B ∧ T'.find? (TEv.stores v) = prog.evT d

/-- Events in front that are not the load leave what it reads as it was. -/
theorem Prog.readsAt_append (prog : Prog) {v : Var} {lt : TEv} {T : List TEv} {d : Pos}
    (X : List TEv) (hX : lt ∉ X) (h : prog.ReadsAt v lt T d) : prog.ReadsAt v lt (X ++ T) d := by
  obtain ⟨B, T', rfl, hB, hf⟩ := h
  exact ⟨X ++ B, T', by simp, by simp [hX, hB], hf⟩

/-! ## What the walk still looks for -/

/-- The walk has found `d` already (`o = some d`), or it has found none, and the first
store into `v` in the trace `T` behind it is `d`'s. -/
def Prog.WantL (prog : Prog) (v : Var) (o : Option Pos) (T : List TEv) (d : Pos) : Prop :=
  o = some d ∨ (o = none ∧ T.find? (TEv.stores v) = prog.evT d)

/-- As `Prog.WantL` for the earlier load's variable once the walk has passed the earlier
load `elT`. Before, the walk has found nothing, and the load, met in `T`, reads `d`. -/
def Prog.WantE (prog : Prog) (v : Var) (elT : TEv) (passed : Bool) (o : Option Pos) (T : List TEv)
    (d : Pos) : Prop :=
  (passed = true ∧ prog.WantL v o T d) ∨ (passed = false ∧ o = none ∧ prog.ReadsAt v elT T d)

/-- A store the walk has found does not depend on the trace behind it. -/
theorem Prog.wantL_some (prog : Prog) {v : Var} {x d : Pos} {T : List TEv} (T' : List TEv)
    (h : prog.WantL v (some x) T d) : prog.WantL v (some x) T' d := by
  rcases h with h | ⟨h, -⟩
  · exact .inl h
  · cases h

/-- As `Prog.wantL_some`, for the earlier load's variable. -/
theorem Prog.wantE_some (prog : Prog) {v : Var} {elT : TEv} {p : Bool} {x d : Pos} {T : List TEv}
    (T' : List TEv) (h : prog.WantE v elT p (some x) T d) : prog.WantE v elT p (some x) T' d := by
  rcases h with ⟨hp, h⟩ | ⟨-, h, -⟩
  · exact .inl ⟨hp, prog.wantL_some T' h⟩
  · cases h

/-- An event that is no store into `v` leaves what the walk looks for as it was. -/
theorem Prog.wantL_cons (prog : Prog) {v : Var} {o : Option Pos} {T : List TEv} {d : Pos} {t : TEv}
    (ht : t.stores v = false) (h : prog.WantL v o T d) : prog.WantL v o (t :: T) d := by
  rcases h with h | ⟨ho, hf⟩
  · exact .inl h
  · exact .inr ⟨ho, by simp [ht, hf]⟩

/-- As `Prog.wantL_cons`, for an event that is not the earlier load either. -/
theorem Prog.wantE_cons (prog : Prog) {v : Var} {elT : TEv} {p : Bool} {o : Option Pos} {T : List TEv}
    {d : Pos} {t : TEv} (ht : t.stores v = false) (hne : t ≠ elT) (h : prog.WantE v elT p o T d) :
    prog.WantE v elT p o (t :: T) d := by
  rcases h with ⟨hp, h⟩ | ⟨hp, ho, h⟩
  · exact .inl ⟨hp, prog.wantL_cons ht h⟩
  · exact .inr ⟨hp, ho, prog.readsAt_append [t] (by simpa using Ne.symm hne) h⟩

/-- One event `t`, at `q`, of the scan: it is the store found when it is the first. -/
theorem Prog.wantL_step (prog : Prog) {v : Var} {o : Option Pos} {T : List TEv} {d q : Pos} {t : TEv}
    (hq : prog.evT q = some t)
    (h : prog.WantL v (if o.isNone && t.stores v then some q else o) T d) : prog.WantL v o (t :: T) d := by
  cases o with
  | some x => exact prog.wantL_some _ (by simpa using h)
  | none =>
    by_cases hs : t.stores v = true
    · simp only [hs, Option.isNone_none, Bool.and_self, ite_true] at h
      rcases h with h | ⟨h, -⟩
      · cases h
        exact .inr ⟨rfl, by simp [hs, hq]⟩
      · cases h
    · simp only [Bool.not_eq_true] at hs
      simp only [hs, Bool.and_false] at h
      exact prog.wantL_cons hs h

/-- As `Prog.wantL_step`, where the store counts only once the walk has passed the earlier load. -/
theorem Prog.wantE_step (prog : Prog) {v : Var} {elT : TEv} {p : Bool} {o : Option Pos} {T : List TEv}
    {d q : Pos} {t : TEv} (hq : prog.evT q = some t) (hne : t ≠ elT)
    (h : prog.WantE v elT p (if p && o.isNone && t.stores v then some q else o) T d) :
    prog.WantE v elT p o (t :: T) d := by
  cases p with
  | false =>
    simp only [Bool.false_and, Bool.false_eq_true, ite_false] at h
    rcases h with ⟨h, -⟩ | ⟨-, ho, h⟩
    · cases h
    · exact .inr ⟨rfl, ho, prog.readsAt_append [t] (by simpa using Ne.symm hne) h⟩
  | true =>
    simp only [Bool.true_and] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact .inl ⟨rfl, prog.wantL_step hq h⟩
    · cases h

/-! ## The scan of one block -/

/-- One event of the scan that is not the earlier load: the `if`s of `Prog.scanState`. -/
def Prog.scanStep (prog : Prog) (la ea : Var) (b i : Nat) (s : WState) : WState :=
  let s1 := if s.ld.isNone && prog.stores la ⟨b, i⟩ then { s with ld := some ⟨b, i⟩ } else s
  if s1.passed && s1.ed.isNone && prog.stores ea ⟨b, i⟩ then { s1 with ed := some ⟨b, i⟩ } else s1

/-- The first `if` of the step: the store into `la`, if none is found yet. -/
theorem Prog.scanStep_ld (prog : Prog) (la ea : Var) (b i : Nat) (s : WState) :
    (prog.scanStep la ea b i s).ld = if s.ld.isNone && prog.stores la ⟨b, i⟩ then some ⟨b, i⟩ else s.ld := by
  unfold Prog.scanStep
  dsimp only
  split <;> split <;> simp_all

/-- The step does not pass the earlier load. -/
theorem Prog.scanStep_passed (prog : Prog) (la ea : Var) (b i : Nat) (s : WState) :
    (prog.scanStep la ea b i s).passed = s.passed := by
  unfold Prog.scanStep
  dsimp only
  split <;> split <;> simp_all

/-- The second `if` of the step: the store into `ea`, once the walk has passed the earlier load. -/
theorem Prog.scanStep_ed (prog : Prog) (la ea : Var) (b i : Nat) (s : WState) :
    (prog.scanStep la ea b i s).ed =
      if s.passed && s.ed.isNone && prog.stores ea ⟨b, i⟩ then some ⟨b, i⟩ else s.ed := by
  unfold Prog.scanStep
  dsimp only
  split <;> split <;> simp_all

/-- The scan stops once it has found both stores. -/
theorem Prog.scanState_done (prog : Prog) {la ea : Var} {el : Pos} {b i : Nat} {s : WState}
    (h : (s.ld.isSome && s.ed.isSome) = true) : prog.scanState la ea el b s (i + 1) = s := by
  unfold Prog.scanState
  rw [ite_eq_left h]

/-- The scan passes the earlier load. -/
theorem Prog.scanState_el (prog : Prog) {la ea : Var} {el : Pos} {b i : Nat} {s : WState}
    (h : ¬ (s.ld.isSome && s.ed.isSome) = true) (hel : (⟨b, i⟩ : Pos) = el) :
    prog.scanState la ea el b s (i + 1) = prog.scanState la ea el b { s with passed := true } i := by
  conv => lhs; unfold Prog.scanState
  rw [ite_eq_right h, ite_eq_left hel]

/-- The scan steps over any other event with `Prog.scanStep`. -/
theorem Prog.scanState_other (prog : Prog) {la ea : Var} {el : Pos} {b i : Nat} {s : WState}
    (h : ¬ (s.ld.isSome && s.ed.isSome) = true) (hel : (⟨b, i⟩ : Pos) ≠ el) :
    prog.scanState la ea el b s (i + 1) = prog.scanState la ea el b (prog.scanStep la ea b i s) i := by
  conv => lhs; unfold Prog.scanState
  rw [ite_eq_right h, ite_eq_right hel]
  rfl

/-- The walk finds a store into the earlier load's variable only once it has passed that load. -/
theorem Prog.scanState_inv (prog : Prog) (la ea : Var) (el : Pos) (b : Nat) :
    ∀ (i : Nat) (s : WState), (s.ed = none ∨ s.passed = true) →
      ((prog.scanState la ea el b s i).ed = none ∨ (prog.scanState la ea el b s i).passed = true)
  | 0, _, h => h
  | i + 1, s, h => by
    by_cases hdone : (s.ld.isSome && s.ed.isSome) = true
    · rw [prog.scanState_done hdone]; exact h
    · by_cases hpos : (⟨b, i⟩ : Pos) = el
      · rw [prog.scanState_el hdone hpos]
        exact Prog.scanState_inv prog la ea el b i _ (.inr rfl)
      · rw [prog.scanState_other hdone hpos]
        apply Prog.scanState_inv prog la ea el b i
        rw [prog.scanStep_ed, prog.scanStep_passed]
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          exact .inr hc.1.1
        · exact h

/-- What the store at `⟨b, i⟩` leaves in the trace. -/
theorem Prog.evT_of (prog : Prog) {b i : Nat} {e : Event} (h : (prog.events b)[i]? = some e) :
    prog.evT ⟨b, i⟩ = some (e.toT b i) := by
  simp [Prog.evT, h]

/-- An event that is not there is no store, and the scan steps over it. -/
theorem Prog.scanStep_none (prog : Prog) (la ea : Var) {b i : Nat} (h : (prog.events b)[i]? = none)
    (s : WState) : prog.scanStep la ea b i s = s := by
  have hst : ∀ v, prog.stores v ⟨b, i⟩ = false := by
    intro v; rw [Prog.stores_eq, h]
  unfold Prog.scanStep
  simp [hst]

/-- **The scan of one block keeps what the walk looks for.** What the state after the
scan of the events before `i` looks for in the trace `R` behind the block, the state
before the scan looks for in the trace of those events followed by `R`. -/
theorem Prog.scan_want (prog : Prog) (la ea : Var) (el : Pos) (b : Nat)
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE) (ld ed : Pos) (R : List TEv) :
    ∀ (i : Nat) (s : WState), (s.ed = none ∨ s.passed = true) →
      prog.WantL la (prog.scanState la ea el b s i).ld R ld →
      prog.WantE ea (ea.loadT el.blk el.idx) (prog.scanState la ea el b s i).passed
        (prog.scanState la ea el b s i).ed R ed →
      prog.WantL la s.ld (prog.evBefore b i ++ R) ld ∧
        prog.WantE ea (ea.loadT el.blk el.idx) s.passed s.ed (prog.evBefore b i ++ R) ed := by
  intro i
  induction i with
  | zero =>
    intro s _ hL hE
    rw [show prog.scanState la ea el b s 0 = s from rfl] at hL hE
    rw [Prog.evBefore_zero, List.nil_append]
    exact ⟨hL, hE⟩
  | succ i ih =>
    intro s hinv hL hE
    by_cases hdone : (s.ld.isSome && s.ed.isSome) = true
    · rw [prog.scanState_done hdone] at hL hE
      simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hdone
      obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hdone
      rw [hx] at hL ⊢
      rw [hy] at hE ⊢
      exact ⟨prog.wantL_some _ hL, prog.wantE_some _ hE⟩
    · by_cases hpos : (⟨b, i⟩ : Pos) = el
      · rw [prog.scanState_el hdone hpos] at hL hE
        obtain ⟨hL', hE'⟩ := ih _ (.inr rfl) hL hE
        subst hpos
        simp only at hel hL' hE' ⊢
        rw [prog.evBefore_succ, hel]
        dsimp only
        rw [Var.loadE_toT, List.cons_append]
        refine ⟨prog.wantL_cons (Var.loadT_stores ..) hL', ?_⟩
        rcases hE' with ⟨-, hE'⟩ | ⟨h, -⟩
        · cases hp : s.passed with
          | true => exact .inl ⟨rfl, prog.wantL_cons (Var.loadT_stores ..) hE'⟩
          | false =>
            have ho : s.ed = none := by
              rcases hinv with h | h
              · exact h
              · rw [hp] at h; cases h
            rw [ho] at hE' ⊢
            rcases hE' with h | ⟨-, hf⟩
            · cases h
            · exact .inr ⟨rfl, rfl, [], _, rfl, by simp, hf⟩
        · cases h
      · rw [prog.scanState_other hdone hpos] at hL hE
        have hinv' : (prog.scanStep la ea b i s).ed = none ∨ (prog.scanStep la ea b i s).passed = true :=
          by
            rw [prog.scanStep_ed, prog.scanStep_passed]
            split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              exact .inr hc.1.1
            · exact hinv
        obtain ⟨hL', hE'⟩ := ih _ hinv' hL hE
        rw [prog.evBefore_succ]
        cases he : (prog.events b)[i]? with
        | none =>
          simp only []
          rw [prog.scanStep_none la ea he] at hL' hE'
          exact ⟨hL', hE'⟩
        | some e =>
          simp only [List.cons_append]
          have hq := prog.evT_of he
          have hst : ∀ v, prog.stores v ⟨b, i⟩ = (e.toT b i).stores v := by
            intro v; rw [Prog.stores_eq, he, Event.toT_stores]
          have hne : e.toT b i ≠ ea.loadT el.blk el.idx := by
            intro h
            obtain ⟨h1, h2⟩ := Event.toT_eq_loadT h
            exact hpos (by rw [h1, h2])
          rw [prog.scanStep_ld, hst] at hL'
          rw [prog.scanStep_ed, prog.scanStep_passed, hst] at hE'
          exact ⟨prog.wantL_step hq hL', prog.wantE_step hq hne hE'⟩

/-! ## The run along the path of blocks the walk took -/

/-- What a run leaves behind an event of its last block starts with the events of that
block before it. -/
theorem Prog.tailOf_split (prog : Prog) (path : List Visit) (k : Nat) :
    ∃ R, prog.tailOf path k = prog.evBefore (here path) k ++ R := by
  cases path with
  | nil => exact ⟨[], by simp [Prog.tailOf, here]⟩
  | cons v rest => exact ⟨_, rfl⟩

/-- **A path of blocks the walk took is a run.** The run stands in `s.b`, and what it left
behind event `end_` holds what the state `s` looks for. -/
theorem Prog.found_run (prog : Prog) (hf : prog.WfFacts) {la ea : Var} {el : Pos}
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE) {ld ed : Pos} :
    ∀ {s : WState} {end_ : Nat}, prog.Found la ea el ld ed s end_ → s.b < prog.n →
      (s.ed = none ∨ s.passed = true) →
      ∃ path, Valid prog path ∧ here path = s.b ∧
        prog.WantL la s.ld (prog.tailOf path end_) ld ∧
        prog.WantE ea (ea.loadT el.blk el.idx) s.passed s.ed (prog.tailOf path end_) ed := by
  intro s end_ h
  induction h with
  | @here s end_ hl he =>
    intro hb hinv
    obtain ⟨ns, hns⟩ := hf.reach _ hb
    obtain ⟨path, hv, hh⟩ := Prog.valid_to hns
    obtain ⟨R, hR⟩ := prog.tailOf_split path end_
    refine ⟨path, hv, hh, ?_⟩
    rw [hR, hh]
    have hp : (prog.scanState la ea el s.b s end_).passed = true := by
      rcases prog.scanState_inv la ea el s.b end_ s hinv with h | h
      · rw [he] at h; cases h
      · exact h
    exact prog.scan_want la ea el s.b hel ld ed R end_ s hinv (.inl hl) (.inl ⟨hp, .inl he⟩)
  | @step s end_ p hp _ ih =>
    intro hb hinv
    have hpn := hf.predLt _ _ hp
    obtain ⟨path, hv, hh, hL, hE⟩ := ih hpn (prog.scanState_inv la ea el s.b end_ s hinv)
    obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    refine ⟨⟨s.b, k⟩ :: path, .cons hv ⟨e, hk, by rw [hep, hh]⟩, rfl, ?_⟩
    have hlen := Prog.tailOf_len prog path
    rw [hh] at hlen
    rw [hlen] at hL hE
    simp only [Prog.tailOf]
    exact prog.scan_want la ea el s.b hel ld ed _ end_ s hinv (prog.wantL_cons rfl hL)
      (prog.wantE_cons rfl (Var.enter_ne_loadT ea el.blk el.idx s.b k) hE)

/-- The run goes on from the later load's block to `c` and visits neither load's block on
the way. -/
theorem Prog.extend_both (prog : Prog) (hf : prog.WfFacts) {ll el : Pos}
    (horder : (el.blk = ll.blk ∧ el.idx < ll.idx) ∨ (el.blk ≠ ll.blk ∧ prog.Dom el.blk ll.blk))
    {c : Nat} (hc : c < prog.n) (hdom : prog.Dom ll.blk c) {path : List Visit} (hv : Valid prog path)
    (hh : here path = ll.blk) :
    ∃ ext : List Visit, Valid prog (ext ++ path) ∧ here (ext ++ path) = c ∧
      ∀ w ∈ ext, w.blk ≠ ll.blk ∧ w.blk ≠ el.blk := by
  obtain ⟨ns, hw⟩ := hf.reach c hc
  rcases horder with ⟨hb, -⟩ | ⟨hne, hGP⟩
  · obtain ⟨ext, hv', hh', hne⟩ := Prog.extend_avoid hdom hw hv hh
    exact ⟨ext, hv', hh', fun w hw' => ⟨hne w hw', hb ▸ hne w hw'⟩⟩
  · exact Prog.extend_avoid2 hGP hdom hne hw hv hh

/-- **The run of a walk.** A walk from the later load `ll` of `la` that passed the earlier
load `el` of `ea` and found the stores `ld` and `ed` gives a run to `c`, in whose trace the
load `ll` reads `ld` and the load `el` reads `ed`. `el` comes before `ll` on every path to
`ll`, and `ll`'s block dominates `c`. -/
theorem Prog.walk_run (prog : Prog) (hf : prog.WfFacts) {la ea : Var} (hne : la ≠ ea) {ll el : Pos}
    (hll : (prog.events ll.blk)[ll.idx]? = some la.loadE)
    (hel : (prog.events el.blk)[el.idx]? = some ea.loadE)
    (horder : (el.blk = ll.blk ∧ el.idx < ll.idx) ∨ (el.blk ≠ ll.blk ∧ prog.Dom el.blk ll.blk))
    {c : Nat} (hc : c < prog.n) (hdom : prog.Dom ll.blk c) {ld ed : Pos}
    (hfd : prog.Found la ea el ld ed ⟨ll.blk, none, none, false⟩ ll.idx) :
    ∃ path, Valid prog path ∧ here path = c ∧
      prog.ReadsAt la (la.loadT ll.blk ll.idx) (prog.trace path) ld ∧
      prog.ReadsAt ea (ea.loadT el.blk el.idx) (prog.trace path) ed := by
  obtain ⟨path0, hv0, hh0, hL, hE⟩ := prog.found_run hf hel hfd (prog.events_lt hll) (.inl rfl)
  have hfind : (prog.tailOf path0 ll.idx).find? (TEv.stores la) = prog.evT ld := by
    rcases hL with h | ⟨-, h⟩
    · cases h
    · exact h
  have hreads : prog.ReadsAt ea (ea.loadT el.blk el.idx) (prog.tailOf path0 ll.idx) ed := by
    rcases hE with ⟨h, -⟩ | ⟨-, -, h⟩
    · cases h
    · exact h
  obtain ⟨ext, hv, hh, hext⟩ := prog.extend_both hf horder hc hdom hv0 hh0
  obtain ⟨X, hX, hXl⟩ := prog.trace_append_avoid (b := ll.blk) ext path0 (fun w hw => (hext w hw).1)
  obtain ⟨X', hX', hXe⟩ := prog.trace_append_avoid (b := el.blk) ext path0 (fun w hw => (hext w hw).2)
  have hXX : X' = X := List.append_cancel_right (hX'.symm.trans hX)
  rw [hXX] at hXe
  obtain ⟨A, hA, hA'⟩ := prog.trace_event (path := path0) (i := ll.idx) (by rw [hh0]; exact hll)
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
  have hel' : ea.loadT el.blk el.idx ≠ la.loadT ll.blk ll.idx := fun h => hne (Var.loadT_inj h).symm
  refine ⟨ext ++ path0, hv, hh, ?_, ?_⟩
  · rw [hX, hA]
    exact ⟨X ++ A, _, by simp, by simp [hlX, hlA], hfind⟩
  · rw [hX, hA, ← List.append_assoc]
    exact prog.readsAt_append _ (by simp [heX, heA]) (prog.readsAt_append [_] (by simp [hel']) hreads)

/-! ## What the loads read -/

/-- A load of the pointer that reads `d` has the value `d` stores. -/
theorem Prog.evalP_of_readsAt (prog : Prog) {T : List TEv} (hc : ∀ t ∈ T, t.constOk = true)
    (hfu : prog.fu = true) {b i : Nat} {d : Pos} {t : TEv}
    (h : prog.ReadsAt .u (TEv.loadU b i) T d) (ht : prog.evT d = some t) :
    prog.evalP T (.load b i) = t.valU := by
  obtain ⟨B, T', rfl, hB, hf⟩ := h
  rw [Prog.evalP_load_skip prog b i B _ (fun x hx h => hB (h ▸ hx))]
  simp only [Prog.evalP, and_self, ite_true, hfu]
  rw [ht] at hf
  exact prog.memU_of_find T' (fun x hx => hc x (by simp [hx])) hf

/-- A load of the second result that reads `d` has the value `d` stores. -/
theorem Prog.evalS_of_readsAt (prog : Prog) {T : List TEv} (hc : ∀ t ∈ T, t.constOk = true)
    (hfs : prog.fs = true) {b i : Nat} {d : Pos} {t : TEv}
    (h : prog.ReadsAt .s (TEv.loadS b i) T d) (ht : prog.evT d = some t) :
    prog.evalS T (.load b i) = t.valS := by
  obtain ⟨B, T', rfl, hB, hf⟩ := h
  rw [Prog.evalS_load_skip prog b i B _ (fun x hx h => hB (h ▸ hx))]
  simp only [Prog.evalS, and_self, ite_true, hfs]
  rw [ht] at hf
  exact prog.memS_of_find T' (fun x hx => hc x (by simp [hx])) hf

end Molint.Memory
