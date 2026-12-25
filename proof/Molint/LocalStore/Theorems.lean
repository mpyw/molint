import Molint.LocalStore.Walk
import Molint.LocalStore.Run

/-!
# A report and the nil that is loaded

For a variable that the rule follows, the rule reports a load exactly when
some run loads a nil value that the rule reports: the nil constant, or a value
from outside that passed a nil check.

* `Prog.reports_sound`: a report means some run loads such a value;
* `Prog.reports_complete`: every run that loads one is reported, when the
  variable is followed, which is when no code that holds the address can store
  into it;
* `Prog.reports_iff`: both.

A variable that is not followed is never reported, by the definition of
`Prog.reports`, and a run can still load nil there (`escaped_nil_missed` in `Counter.lean`).

The proofs use two facts about the model and nothing about the generator:
`Prog.wf` (`Model.lean`), and the walk's own correctness
(`Prog.mem_storesReaching`, `Walk.lean`). The run is built from the graph, not
from the rule's steps.

These theorems replace the claims `WitnessNeverBlocked`,
`ReportMeansANilIsLoaded` and `ConstantNilIsReported` of the former FSL specs
`local_store*`, written for a program of one shape, and removed from the
repository.
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-! ## What `Prog.wf` gives -/

/-- What `Prog.wf` says, one fact at a time. -/
structure Prog.WfFacts (prog : Prog) : Prop where
  pos : 0 < prog.n
  retLt : prog.ret < prog.n
  posLe : prog.pos ≤ prog.len prog.ret
  entry : prog.preds 0 = []
  predsLt : ∀ b < prog.n, ∀ p ∈ prog.preds b, p < prog.n
  reach : ∀ b < prog.n, b ∈ prog.reachFrom 0 prog.n
  holds : prog.followed = true → ∀ blk ∈ prog.blocks, ∀ ev ∈ blk.events,
    ∀ eff, ev = .hold eff → eff = .keeps
  dead : ∀ blk ∈ prog.blocks, ∀ ev ∈ blk.events, ∀ op chk, ev = .store op chk →
    (chk.apply op.val).isSome = true

theorem Prog.wf_facts (prog : Prog) (h : prog.wf = true) : prog.WfFacts := by
  simp only [Prog.wf, Prog.wfParts, List.all_cons, List.all_nil, Bool.and_true,
    Bool.and_eq_true] at h
  obtain ⟨hs, hh, hd⟩ := h
  simp only [Prog.shapeOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, List.isEmpty_iff] at hs
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hs
  refine ⟨h1, h2, h3, h4, fun b hb p hp => by simpa using h5 b hb p hp,
    fun b hb => by simpa using h6 b hb, ?_, ?_⟩
  · intro hf blk hblk ev hev eff hev'
    subst hev'
    simp only [Prog.holdsOk, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true] at hh
    rcases hh with hh | hh
    · rw [hf] at hh; cases hh
    · simpa using hh blk hblk (.hold eff) hev
  · intro blk hblk ev hev op chk hev'
    subst hev'
    simp only [Prog.deadOk, List.all_eq_true] at hd
    exact hd blk hblk _ hev

/-- Every edge comes from a block, whichever block it enters. -/
theorem Prog.WfFacts.preds_lt {prog : Prog} (h : prog.WfFacts) :
    ∀ b, ∀ p ∈ prog.preds b, p < prog.n := by
  intro b p hp
  by_cases hb : b < prog.n
  · exact h.predsLt b hb p hp
  · have : prog.preds b = [] := by
      unfold Prog.preds
      have : prog.blocks[b]? = none := by
        simp only [Prog.n] at hb
        exact List.getElem?_eq_none (by omega)
      simp [this]
    simp [this] at hp

/-! ## The events a run can pass -/

/-- An event whose run goes on: a check on a store can pass, and code that
holds the address keeps what it holds. -/
def Event.tame : Event → Bool
  | .alloc => true
  | .store op chk => (chk.apply op.val).isSome
  | .hold eff => eff == .keeps

/-- Every event of every block is tame. -/
def Prog.Tame (prog : Prog) : Prop := ∀ b, ∀ ev ∈ prog.events b, ev.tame = true

theorem Prog.WfFacts.tame {prog : Prog} (h : prog.WfFacts) (hf : prog.followed = true) :
    prog.Tame := by
  intro b ev hev
  unfold Prog.events at hev
  cases hb : prog.blocks[b]? with
  | none => simp [hb] at hev
  | some blk =>
    simp only [hb] at hev
    have hmem : blk ∈ prog.blocks := List.mem_of_getElem? hb
    cases ev with
    | alloc => rfl
    | store op chk => exact h.dead blk hmem _ hev op chk rfl
    | hold eff => simpa [Event.tame] using h.holds hf blk hmem _ hev eff rfl

theorem Event.exec_stores {ev : Event} (h : ev.stores = true) (v : PV) :
    ev.exec v = ev.written := by
  cases ev <;> simp_all [Event.stores, Event.exec, Event.written]

/-- A block of tame events runs to the end of any prefix, and the value is the
last store's, or the value it was entered with when the prefix has none. -/
theorem Prog.runTo_spec (prog : Prog) (b : Nat) (ht : ∀ ev ∈ prog.events b, ev.tame = true) :
    ∀ (e : Nat) (v : PV), ∃ w, prog.runTo b e v = some w
      ∧ (prog.lastStore b e = none → w = v)
      ∧ (∀ i, prog.lastStore b e = some i → ∃ ev, prog.eventAt b i = some ev ∧ ev.written = some w)
  | 0, v => ⟨v, rfl, fun _ => rfl, fun i hi => by simp [Prog.lastStore] at hi⟩
  | e + 1, v => by
    obtain ⟨w, hw, hn, hs⟩ := Prog.runTo_spec prog b ht e v
    cases hev : prog.eventAt b e with
    | none =>
      have hl : prog.lastStore b (e + 1) = prog.lastStore b e := by
        simp [Prog.lastStore, hev]
      refine ⟨w, ?_, fun h => hn (hl ▸ h), fun i hi => hs i (hl ▸ hi)⟩
      simp [Prog.runTo, hw, hev]
    | some ev =>
      have hmem : ev ∈ prog.events b := by
        unfold Prog.eventAt at hev
        exact List.mem_of_getElem? hev
      have htame := ht ev hmem
      by_cases hst : ev.stores = true
      · have hl : prog.lastStore b (e + 1) = some e := by simp [Prog.lastStore, hev, hst]
        have hwr : ∃ w', ev.written = some w' := by
          cases ev with
          | alloc => exact ⟨_, rfl⟩
          | store op chk =>
            simp only [Event.tame] at htame
            exact Option.isSome_iff_exists.mp htame
          | hold _ => simp [Event.stores] at hst
        obtain ⟨w', hw'⟩ := hwr
        refine ⟨w', ?_, fun h => by simp [hl] at h, fun i hi => ?_⟩
        · simp [Prog.runTo, hw, hev, Event.exec_stores hst, hw']
        · rw [hl] at hi
          cases hi
          exact ⟨ev, hev, hw'⟩
      · have hst' : ev.stores = false := by simpa using hst
        have hl : prog.lastStore b (e + 1) = prog.lastStore b e := by
          simp [Prog.lastStore, hev, hst']
        cases ev with
        | alloc => simp [Event.stores] at hst'
        | store op chk => simp [Event.stores] at hst'
        | hold eff =>
          have hk : eff = .keeps := by simpa [Event.tame] using htame
          subst hk
          refine ⟨w, ?_, fun h => hn (hl ▸ h), fun i hi => hs i (hl ▸ hi)⟩
          simp [Prog.runTo, hw, hev, Event.exec, Effect.apply]

theorem Prog.after_cons (prog : Prog) (c : Nat) (path : List Nat) :
    prog.after (c :: path) = (prog.after path).bind (prog.runTo c (prog.len c)) := rfl

/-- A run that passes `b` with tame events goes on. -/
theorem Prog.after_some (prog : Prog) (ht : prog.Tame) :
    ∀ {path : List Nat}, Valid prog path → ∃ v, prog.after path = some v
  | _, .start => by
    obtain ⟨w, hw, -⟩ := Prog.runTo_spec prog 0 (ht 0) (prog.len 0) .nonNil
    exact ⟨w, by simp [Prog.after, hw]⟩
  | _, .next (c := c) hv _ => by
    obtain ⟨v, hv'⟩ := Prog.after_some prog ht hv
    obtain ⟨w, hw, -⟩ := Prog.runTo_spec prog c (ht c) (prog.len c) v
    exact ⟨w, by rw [Prog.after_cons, hv']; simpa using hw⟩

/-! ## Stores that bring a nil value -/

/-- A store whose value the rule calls nil leaves a value that the run
reports. -/
theorem Prog.badAt_written {prog : Prog} {d : Pos} {ev : Event}
    (ht : ev.tame = true) (hev : prog.eventAt d.blk d.idx = some ev) (h : prog.badAt d = true) :
    ∃ w, ev.written = some w ∧ w.reportable = true := by
  unfold Prog.badAt at h
  rw [hev] at h
  cases ev with
  | alloc => exact ⟨.nilC, rfl, rfl⟩
  | hold _ => simp at h
  | store op chk =>
    cases chk <;> cases op <;>
      simp_all [Op.isBad, Event.written, Event.tame, Op.val, Check.apply, PV.reportable]

/-- The other way: a value that a run reports was left by a store the rule
calls nil. -/
theorem Prog.written_badAt {prog : Prog} {d : Pos} {ev : Event} {w : PV}
    (hev : prog.eventAt d.blk d.idx = some ev) (hw : ev.written = some w)
    (hr : w.reportable = true) : prog.badAt d = true := by
  unfold Prog.badAt
  rw [hev]
  cases ev with
  | alloc => rfl
  | hold _ => simp [Event.written] at hw
  | store op chk =>
    cases chk <;> cases op <;>
      simp [Event.written, Op.val, Check.apply] at hw <;> subst hw <;>
      simp_all [Op.isBad, PV.reportable]

/-! ## Soundness -/

/-- A run to any block that the entry reaches. -/
theorem Prog.valid_of_reach {prog : Prog} {c : Nat} (h : prog.Reach 0 c) :
    ∃ rest, Valid prog (c :: rest) := by
  induction h with
  | refl => exact ⟨[], .start⟩
  | @tail b c _ hs ih =>
    obtain ⟨rest, hv⟩ := ih
    exact ⟨b :: rest, .next hv hs⟩

/-- A search finds only blocks that can be reached. -/
theorem Prog.reachFrom_reach (prog : Prog) (a : Nat) :
    ∀ (f x : Nat), x ∈ prog.reachFrom a f → prog.Reach a x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [Prog.reachFrom, List.mem_singleton] at hx
    subst hx
    exact .refl _
  | succ f ih =>
    intro x hx
    simp only [Prog.reachFrom, Prog.grow, List.mem_append, List.mem_filter] at hx
    rcases hx with hx | ⟨_, hx⟩
    · exact ih x hx
    · simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at hx
      obtain ⟨_, p, hp, hpred⟩ := hx
      exact .tail (ih _ hpred) hp

/-- A run stands in every block of a program that passes `Prog.wf`. -/
theorem Prog.WfFacts.valid_to {prog : Prog} (h : prog.WfFacts) {b : Nat} (hb : b < prog.n) :
    ∃ rest, Valid prog (b :: rest) :=
  Prog.valid_of_reach (prog.reachFrom_reach 0 prog.n b (h.reach b hb))

/-- Before the latest block of a run, the value is known. -/
theorem Prog.after_tail (prog : Prog) (ht : prog.Tame) {b : Nat} {rest : List Nat}
    (hv : Valid prog (b :: rest)) : ∃ v, prog.after rest = some v := by
  cases hv with
  | start => exact ⟨.nonNil, rfl⟩
  | next hv' _ => exact Prog.after_some prog ht hv'

/-- **A store that reaches the load, and brings a nil value, is a run that
loads one.** The run goes from the entry to the store's block, then along the
blocks the walk went back through. -/
theorem Prog.reaches_run {prog : Prog} (h : prog.WfFacts) (ht : prog.Tame)
    {b e : Nat} {d : Pos} (hr : prog.Reaches b e d) :
    b < prog.n → prog.badAt d = true →
      ∃ path, Valid prog (b :: path) ∧
        ∃ v, prog.valueAt (b :: path) e = some v ∧ v.reportable = true := by
  induction hr with
  | @here b e i hl =>
    intro hb hbad
    obtain ⟨rest, hv⟩ := h.valid_to hb
    obtain ⟨v0, hv0⟩ := Prog.after_tail prog ht hv
    obtain ⟨w, hw, -, hs⟩ := Prog.runTo_spec prog b (ht b) e v0
    obtain ⟨ev, hev, hwr⟩ := hs i hl
    obtain ⟨w', hw', hr'⟩ := Prog.badAt_written (ht b ev (List.mem_of_getElem? hev)) hev hbad
    rw [hwr] at hw'
    cases hw'
    exact ⟨rest, hv, w, by simp [Prog.valueAt, hv0, hw], hr'⟩
  | @back b e p d hl hp hr ih =>
    intro hb hbad
    obtain ⟨path, hv, v, hval, hrep⟩ := ih (h.preds_lt b p hp) hbad
    obtain ⟨w, hw, hn, -⟩ := Prog.runTo_spec prog b (ht b) e v
    refine ⟨p :: path, .next hv hp, w, ?_, by rw [hn hl]; exact hrep⟩
    simp only [Prog.valueAt, Prog.after] at hval ⊢
    simp [hval, hw]

/-- **A report means some run loads a nil value that the rule reports.** For
any program that passes `Prog.wf`, whatever its loops. -/
theorem Prog.reports_sound {prog : Prog} (hwf : prog.wf = true) (h : prog.reports = true) :
    ∃ path, prog.Returns path := by
  have hfacts := Prog.wf_facts prog hwf
  unfold Prog.reports at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hf, hn⟩ := h
  have ht := hfacts.tame hf
  unfold Prog.loadIsNil at hn
  simp only [List.any_eq_true] at hn
  obtain ⟨d, hd, hbad⟩ := hn
  have hr := (Prog.mem_storesReaching prog hfacts.preds_lt).mp hd
  obtain ⟨path, hv, v, hval, hrep⟩ := Prog.reaches_run hfacts ht hr hfacts.retLt hbad
  exact ⟨prog.ret :: path, hv, by simp, v, hval, hrep⟩

/-! ## Completeness -/

/-- **A run that loads a nil value that the rule reports goes back to a store
that reaches the load and the rule calls nil.** -/
theorem Prog.run_reaches {prog : Prog} (ht : prog.Tame) {path : List Nat}
    (hv : Valid prog path) :
    ∀ (e : Nat) (v : PV), prog.valueAt path e = some v → v.reportable = true →
      ∃ b d, path.head? = some b ∧ prog.Reaches b e d ∧ prog.badAt d = true := by
  induction hv with
  | start =>
    intro e v hval hrep
    obtain ⟨w, hw, hn, hs⟩ := Prog.runTo_spec prog 0 (ht 0) e .nonNil
    simp only [Prog.valueAt, Prog.after, Option.bind_some] at hval
    rw [hw] at hval
    cases hval
    cases hl : prog.lastStore 0 e with
    | none => rw [hn hl] at hrep; simp [PV.reportable] at hrep
    | some i =>
      obtain ⟨ev, hev, hwr⟩ := hs i hl
      exact ⟨0, ⟨0, i⟩, rfl, .here hl, Prog.written_badAt hev hwr hrep⟩
  | @next c b rest hv' hp ih =>
    intro e v hval hrep
    obtain ⟨v0, hv0⟩ := Prog.after_some prog ht hv'
    obtain ⟨w, hw, hn, hs⟩ := Prog.runTo_spec prog c (ht c) e v0
    simp only [Prog.valueAt, hv0, Option.bind_some] at hval
    rw [hw] at hval
    cases hval
    cases hl : prog.lastStore c e with
    | some i =>
      obtain ⟨ev, hev, hwr⟩ := hs i hl
      exact ⟨c, ⟨c, i⟩, rfl, .here hl, Prog.written_badAt hev hwr hrep⟩
    | none =>
      rw [hn hl] at hrep
      have hval' : prog.valueAt (b :: rest) (prog.len b) = some v0 := by
        simp [Prog.valueAt, Prog.after] at hv0 ⊢
        exact hv0
      obtain ⟨b', d, hb', hr, hbad⟩ := ih (prog.len b) v0 hval' hrep
      simp only [List.head?_cons, Option.some.injEq] at hb'
      subst hb'
      exact ⟨c, d, rfl, .back hl hp hr, hbad⟩

/-- **A run that loads a nil value is reported, when the variable is
followed.** No code that holds the address of a followed variable can store
into it, so the last store before the load is a store of the function. -/
theorem Prog.reports_complete {prog : Prog} (hwf : prog.wf = true)
    (hf : prog.followed = true) {path : List Nat} (h : prog.Returns path) :
    prog.reports = true := by
  have hfacts := Prog.wf_facts prog hwf
  have ht := hfacts.tame hf
  obtain ⟨hv, hh, v, hval, hrep⟩ := h
  obtain ⟨b, d, hb, hr, hbad⟩ := Prog.run_reaches ht hv prog.pos v hval hrep
  rw [hh] at hb
  cases hb
  have hd := (Prog.mem_storesReaching prog hfacts.preds_lt).mpr hr
  unfold Prog.reports Prog.loadIsNil
  simp only [Bool.and_eq_true, List.any_eq_true]
  exact ⟨hf, d, hd, hbad⟩

/-- **For a variable that the rule follows, it reports the load exactly when
some run loads a nil value that it reports.** -/
theorem Prog.reports_iff {prog : Prog} (hwf : prog.wf = true) (hf : prog.followed = true) :
    prog.reports = true ↔ ∃ path, prog.Returns path :=
  ⟨Prog.reports_sound hwf, fun ⟨_, h⟩ => Prog.reports_complete hwf hf h⟩

end Molint.LocalStore
