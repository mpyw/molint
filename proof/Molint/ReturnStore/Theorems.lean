import Molint.ReturnStore.Run

/-!
# A report and the nil that is returned

`return-nil` judges the value the return stores. A deferred literal that
stores into the result variable then decides what the caller gets. So the
verdict and the returned nil agree exactly when no literal writes the
variable. When one does, the verdict is no longer about the run, in either
direction. design/rules.md accepts both: the return says nil, and nilaway
is the tool for the rest.

These theorems replace the former spec `return_store_deferred`, written in
FSL and removed from the repository.
-/

namespace Molint.ReturnStore

/-- Literals that only load the variable leave what the return stored. -/
theorem applyAll_keeps {es : List Effect} (h : ∀ e ∈ es, e = .keeps) (v : Val) :
    applyAll es v = [v] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : e = .keeps := h e (by simp)
    subst he
    simp [applyAll, Effect.apply, ih (fun e' he' => h e' (by simp [he']))]

/-- **With no literal that writes the variable, a report is exact**: the
rule reports `return V` when some run returns the nil constant, and only
then. -/
theorem reports_iff_returns_nil {prog : Prog} (h : ∀ e ∈ prog.deferred, e = .keeps) :
    prog.reports = true ↔ prog.Returns .nilC := by
  unfold Prog.reports Prog.Returns
  simp only [applyAll_keeps h]
  cases hs : prog.stored <;> simp [Operand.vals]

/-- A literal that writes the variable gives the result the same values
whatever the return stored. -/
theorem applyAll_independent :
    ∀ (es : List Effect), (∃ e ∈ es, e ≠ .keeps) → ∀ (v v' w : Val),
      w ∈ applyAll es v ↔ w ∈ applyAll es v'
  | [], ⟨_, h, _⟩, _, _, _ => by simp at h
  | e :: es, ⟨x, hx, hne⟩, v, v', w => by
    by_cases he : e = .keeps
    · subst he
      have hxs : x ∈ es := by
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact absurd rfl hne
        · exact hxs
      simpa [applyAll, Effect.apply] using applyAll_independent es ⟨x, hxs, hne⟩ v v' w
    · cases e <;> simp_all [applyAll, Effect.apply]

theorem Operand.vals_nonempty (s : Operand) : ∃ w, w ∈ s.vals := by
  cases s <;> simp [Operand.vals]

/-- **A literal that writes the variable makes the run independent of what
the return stored.** -/
theorem returns_independent {s s' : Operand} {d : List Effect} (h : ∃ e ∈ d, e ≠ .keeps)
    (v : Val) : (Prog.mk s d).Returns v ↔ (Prog.mk s' d).Returns v := by
  obtain ⟨w0, hw0⟩ := s.vals_nonempty
  obtain ⟨w0', hw0'⟩ := s'.vals_nonempty
  unfold Prog.Returns
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w0', hw0', (applyAll_independent d h w w0' v).mp hv⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨w0, hw0, (applyAll_independent d h w w0 v).mp hv⟩

/-- **The verdict is the run's, for every return, exactly when no deferred
literal writes the variable.** -/
theorem agree_iff_no_writes (d : List Effect) :
    (∀ s : Operand, (Prog.mk s d).reports = true ↔ (Prog.mk s d).Returns .nilC) ↔
      ∀ e ∈ d, e = .keeps := by
  constructor
  · intro h
    refine Classical.byContradiction fun hn => ?_
    have hw : ∃ e ∈ d, e ≠ .keeps := by
      by_cases hall : ∀ e ∈ d, e = .keeps
      · exact absurd hall hn
      · simpa using hall
    have h1 := (h .nilC).mp (by simp [Prog.reports])
    have h2 := (returns_independent (s' := .lit) hw .nilC).mp h1
    have h3 := (h .lit).mpr h2
    simp [Prog.reports] at h3
  · intro hd s
    exact reports_iff_returns_nil (prog := ⟨s, d⟩) hd

/-- An accepted gap: `defer func() { p = &T{} }(); return nil` is reported,
and the caller gets a non-nil pointer. -/
theorem report_not_returned :
    ∃ prog : Prog, prog.reports = true ∧ ∀ v, prog.Returns v → v ≠ .nilC := by
  refine ⟨⟨.nilC, [.setsLit]⟩, by decide, ?_⟩
  rintro v ⟨w, hw, hv⟩
  simp [Operand.vals, applyAll, Effect.apply] at hw hv
  subst hv
  simp

/-- The other way: `defer func() { p = nil }(); return &T{}` is not
reported, and the caller gets nil. -/
theorem nil_not_reported :
    ∃ prog : Prog, prog.reports = false ∧ prog.Returns .nilC :=
  ⟨⟨.lit, [.setsNil]⟩, by decide, ⟨.nonNil, by simp [Operand.vals], by simp [applyAll, Effect.apply]⟩⟩

end Molint.ReturnStore
