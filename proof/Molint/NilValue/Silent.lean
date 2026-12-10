import Molint.NilValue.Complete

/-!
# What the rule does not report

A value from outside the function, a call's result or a parameter, is not a
nil value. A check on the way can make it one (`v == nil`, then it is
`nilChecked` in a run), and nothing else can. An `&T{}` is never one. A
value checked non-nil is not one, whatever it is.

Soundness already says that a report needs a run that reaches the use with
a nil. These theorems say it the other way round, as what the rule is silent
on, so that a change which made it guess at an unknown value would break a
theorem, not only a fixture. They hold for every program, with no `Prog.wf`.
-/

namespace Molint.NilValue

/-- **A value that is `&T{}` or from outside is not reported**, whatever the
rest of the program is, so long as no `v == nil` check is on it. -/
theorem Prog.silent_value_outside {prog : Prog}
    (hv : prog.retV = .lit ∨ prog.retV = .out) (hc : prog.retCheck ≠ .isNil) :
    prog.reports = false := by
  unfold Prog.reports
  cases hrc : prog.retCheck with
  | isNil => exact absurd hrc hc
  | notNil => simp [Prog.fuel, Prog.isNilGo]
  | absent => rcases hv with h | h <;> simp [Prog.fuel, Prog.isNilGo, h]

/-- **A value checked non-nil at the use is not reported**, whatever it is. -/
theorem Prog.silent_checked_notNil {prog : Prog} (hc : prog.retCheck = .notNil) :
    prog.reports = false := by
  simp [Prog.reports, Prog.fuel, Prog.isNilGo, hc]

/-- No value of the program is the nil constant, and no `v == nil` check is
in it: the only nils the rule reports. -/
def Prog.NoNil (prog : Prog) : Prop :=
  prog.retV ≠ .nilC ∧ prog.retCheck ≠ .isNil ∧
    ∀ ph ∈ prog.phis, ∀ op ∈ ph.ops, op.val ≠ .nilC ∧ op.check ≠ .isNil

theorem silent_no_nil {prog : Prog} (hn : prog.NoNil) :
    ∀ (fuel : Nat) (vis : List Nat) (v : Val) (chk : Check), v ≠ .nilC → chk ≠ .isNil →
      prog.isNilGo fuel vis v chk = false := by
  intro fuel
  induction fuel with
  | zero => intro vis v chk _ _; simp [Prog.isNilGo]
  | succ fuel ih =>
    intro vis v chk hv hc
    cases chk with
    | isNil => exact absurd rfl hc
    | notNil => simp [Prog.isNilGo]
    | absent =>
      cases v with
      | nilC => exact absurd rfl hv
      | lit => simp [Prog.isNilGo]
      | out => simp [Prog.isNilGo]
      | phi id =>
        simp only [Prog.isNilGo]
        by_cases hid : id ∈ vis
        · simp [hid]
        · simp only [hid, ite_false]
          cases hph : prog.phis[id]? with
          | none => rfl
          | some ph =>
            simp only [List.any_eq_false]
            intro op hop
            have := hn.2.2 ph (List.mem_of_getElem? hph) op hop
            simpa using ih (id :: vis) op.val op.check this.1 this.2

/-- **A program with no nil constant and no `v == nil` check is never
reported**: a value from outside is not a nil value. -/
theorem Prog.silent_no_nil {prog : Prog} (hn : prog.NoNil) : prog.reports = false :=
  Molint.NilValue.silent_no_nil hn _ _ _ _ hn.1 hn.2.1

end Molint.NilValue
