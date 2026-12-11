import Molint.NilValue.Complete

/-!
# What the rule does not report

A value from outside the function, a call's result or a parameter, is not a
bad value. A check on the way can make it one (`v == bad`, then it is
`badChecked` in a run), and nothing else can. A built value, such as `&T{}`,
is never one. A value checked `!= bad` is not one, whatever it is.

Soundness already says that a report needs a run that reaches the use with
a bad value. These theorems say it the other way round, as what the rule is silent
on, so that a change which made it guess at an unknown value would break a
theorem, not only a fixture. They hold for every program, with no `Prog.wf`.
-/

namespace Molint.NilValue

/-- **A built value or one from outside is not reported**, whatever the rest
of the program is, so long as no `v == bad` check is on it. -/
theorem Prog.silent_value_outside {prog : Prog}
    (hv : prog.retV = .built ∨ prog.retV = .out) (hc : prog.retCheck ≠ .isBad) :
    prog.reports = false := by
  unfold Prog.reports
  cases hrc : prog.retCheck with
  | isBad => exact absurd hrc hc
  | notBad => simp [Prog.fuel, Prog.isBadGo]
  | absent => rcases hv with h | h <;> simp [Prog.fuel, Prog.isBadGo, h]

/-- **A value checked `!= bad` at the use is not reported**, whatever it is. -/
theorem Prog.silent_checked_notBad {prog : Prog} (hc : prog.retCheck = .notBad) :
    prog.reports = false := by
  simp [Prog.reports, Prog.fuel, Prog.isBadGo, hc]

/-- No value of the program is the bad constant, and no `v == bad` check is
in it: the only bad values the rule reports. -/
def Prog.NoBad (prog : Prog) : Prop :=
  prog.retV ≠ .bad ∧ prog.retCheck ≠ .isBad ∧
    ∀ ph ∈ prog.phis, ∀ op ∈ ph.ops, op.val ≠ .bad ∧ op.check ≠ .isBad

theorem silent_no_bad {prog : Prog} (hn : prog.NoBad) :
    ∀ (fuel : Nat) (vis : List Nat) (v : Val) (chk : Check), v ≠ .bad → chk ≠ .isBad →
      prog.isBadGo fuel vis v chk = false := by
  intro fuel
  induction fuel with
  | zero => intro vis v chk _ _; simp [Prog.isBadGo]
  | succ fuel ih =>
    intro vis v chk hv hc
    cases chk with
    | isBad => exact absurd rfl hc
    | notBad => simp [Prog.isBadGo]
    | absent =>
      cases v with
      | bad => exact absurd rfl hv
      | built => simp [Prog.isBadGo]
      | out => simp [Prog.isBadGo]
      | phi id =>
        simp only [Prog.isBadGo]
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

/-- **A program with no bad constant and no `v == bad` check is never
reported**: a value from outside is not a bad value. -/
theorem Prog.silent_no_bad {prog : Prog} (hn : prog.NoBad) : prog.reports = false :=
  Molint.NilValue.silent_no_bad hn _ _ _ _ hn.1 hn.2.1

end Molint.NilValue
