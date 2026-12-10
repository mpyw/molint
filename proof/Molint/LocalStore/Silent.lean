import Molint.LocalStore.Theorems

/-!
# What the rule says, and what it is silent on

* A variable whose address is used by code that may store into it is not
  followed, and the rule is silent on its loads (`silent_unfollowed`,
  `followed_iff`). A function literal that only loads it keeps it followed
  (`loadsOnly_followed`).
* A report has a cause: the `Alloc`, a store of the nil constant, or a store
  of a value checked nil. A value from outside, or an `&T{}`, with no check
  that says nil, is never what is reported (`reports_cause`,
  `silent_no_nil_source`).
* A store before the load in its own block kills every store before it
  (`reports_of_local_store`).
* The rule is what `Prog.Reaches` says, with no walk and no fuel
  (`reports_iff_reaches`).
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-! ## Followed -/

/-- A variable is followed exactly when nothing that can store uses its
address. -/
theorem Escape.followed_iff (e : Escape) :
    e.followed = true ↔ e = .noEscape ∨ e = .loadsOnly := by
  cases e <;> simp [Escape.followed]

/-- A function literal that captures the variable and only loads it keeps it
followed: `defer func() { if err != nil { log(err) } }()`. -/
theorem loadsOnly_followed : Escape.loadsOnly.followed = true := rfl

/-- A function literal that stores into the variable, or `&x` passed to a call
or stored somewhere, makes the variable not followed. -/
theorem storesInto_not_followed : Escape.storesInto.followed = false := rfl

theorem addrPassed_not_followed : Escape.addrPassed.followed = false := rfl

/-- **A variable that is not followed is never reported.** -/
theorem Prog.silent_unfollowed {prog : Prog} (h : prog.followed = false) :
    prog.reports = false := by
  simp [Prog.reports, h]

/-! ## The cause of a report -/

/-- **A report has a cause**: the `Alloc`, which stores the nil constant, or a
store that reaches the load whose operand is the nil constant, or is checked
nil. -/
theorem Prog.reports_cause {prog : Prog} (h : prog.reports = true) :
    prog.followed = true ∧ ∃ d ∈ prog.storesReaching,
      prog.eventAt d.blk d.idx = some .alloc ∨
      ∃ op chk, prog.eventAt d.blk d.idx = some (.store op chk) ∧
        (chk = .isNil ∨ (chk = .absent ∧ op = .nilC)) := by
  unfold Prog.reports Prog.loadIsNil at h
  simp only [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨hf, d, hd, hbad⟩ := h
  refine ⟨hf, d, hd, ?_⟩
  unfold Prog.badAt at hbad
  cases hev : prog.eventAt d.blk d.idx with
  | none => simp [hev] at hbad
  | some ev =>
    rw [hev] at hbad
    cases ev with
    | alloc => exact Or.inl rfl
    | hold _ => simp at hbad
    | store op chk =>
      refine Or.inr ⟨op, chk, rfl, ?_⟩
      cases chk <;> cases op <;> simp_all [Op.isBad]

/-- **A program with no source of nil is never reported**: no `Alloc`, no store
of the nil constant, and no store checked nil. -/
theorem Prog.silent_no_nil_source {prog : Prog}
    (h : ∀ b i, prog.eventAt b i ≠ some .alloc ∧
      ∀ op chk, prog.eventAt b i = some (.store op chk) →
        chk ≠ .isNil ∧ ¬(chk = .absent ∧ op = .nilC)) :
    prog.reports = false := by
  cases hr : prog.reports with
  | false => rfl
  | true =>
    obtain ⟨-, d, -, hc⟩ := Prog.reports_cause hr
    rcases hc with hc | ⟨op, chk, hev, hchk⟩
    · exact absurd hc (h d.blk d.idx).1
    · have := (h d.blk d.idx).2 op chk hev
      rcases hchk with hchk | hchk
      · exact absurd hchk this.1
      · exact absurd hchk this.2

/-- **A value from outside is not reported unless a check says it is nil.**
A store of one that no check on the way says is nil is never the cause. -/
theorem Prog.silent_outside_unchecked {prog : Prog} {d : Pos}
    (hev : prog.eventAt d.blk d.idx = some (.store .out .absent)) : prog.badAt d = false := by
  simp [Prog.badAt, hev, Op.isBad]

/-- An `&T{}` is never reported, except under a check that it is nil, which no
run passes (`dead_check_unsound`). -/
theorem Prog.silent_built_unchecked {prog : Prog} {d : Pos}
    (hev : prog.eventAt d.blk d.idx = some (.store .built .absent)) : prog.badAt d = false := by
  simp [Prog.badAt, hev, Op.isBad]

/-! ## The load's own block -/

/-- **A store before the load in its own block kills every store before it.**
Only that store is judged. -/
theorem Prog.reports_of_local_store {prog : Prog} {i : Nat}
    (h : prog.lastStore prog.ret prog.pos = some i) :
    prog.reports = (prog.followed && prog.badAt ⟨prog.ret, i⟩) := by
  unfold Prog.reports Prog.loadIsNil Prog.storesReaching
  have : prog.storesWalk (prog.n + 1) prog.ret prog.pos [] [] = ([], [⟨prog.ret, i⟩]) := by
    rw [Prog.storesWalk_succ, h]
    rfl
  rw [this]
  simp

/-- **The rule, with no walk and no fuel**: a followed variable is reported
when some store reaches the load and brings a nil value. -/
theorem Prog.reports_iff_reaches {prog : Prog} (hg : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) :
    prog.reports = true ↔
      prog.followed = true ∧ ∃ d, prog.Reaches prog.ret prog.pos d ∧ prog.badAt d = true := by
  unfold Prog.reports Prog.loadIsNil
  simp only [Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨hf, d, hd, hb⟩
    exact ⟨hf, d, (Prog.mem_storesReaching prog hg).mp hd, hb⟩
  · rintro ⟨hf, d, hd, hb⟩
    exact ⟨hf, d, (Prog.mem_storesReaching prog hg).mpr hd, hb⟩

end Molint.LocalStore
