import Molint.LocalStore.Runs
import Molint.LocalStore.Theorems

/-!
# The list of values is the set of values the runs give

`Prog.runs_iff`: a value is listed exactly when some run within the budget
reads it at the load, when the search was not cut. `Prog.runs_iff_returns`:
the one kind of value that `Prog.Returns` asks for is among them exactly when
`Returns` holds of a run within the budget. `Prog.reports_of_runs`: a listed
value that the rule reports means the rule reports the load.
-/

namespace Molint.LocalStore

open Molint.Pairing (PV)

theorem Prog.mem_leaving {prog : Prog} {b c : Nat} : c ∈ prog.leaving b ↔ b ∈ prog.preds c := by
  simp only [Prog.leaving, List.mem_filter, List.mem_range, List.contains_iff_mem]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    unfold Prog.preds at h
    unfold Prog.n
    cases hb : prog.blocks[c]? with
    | none => simp [hb] at h
    | some blk => exact (List.getElem?_eq_some_iff.mp hb).1

theorem Valid.tail {prog : Prog} {v : Nat} {q : List Nat} (hq : q ≠ []) (h : Valid prog (v :: q)) :
    Valid prog q := by
  cases h with
  | start => exact absurd rfl hq
  | next hb _ => exact hb

theorem Valid.cons_iff {prog : Prog} {b : Nat} {rest : List Nat} (h : Valid prog (b :: rest))
    (v : Nat) : Valid prog (v :: b :: rest) ↔ v ∈ prog.leaving b := by
  rw [Prog.mem_leaving]
  constructor
  · intro hv
    cases hv with
    | next _ hp => exact hp
  · intro hp
    exact .next h hp

theorem Prog.run_cons_iff {prog : Prog} {visits : List Nat} (h : Valid prog (visits ++ [0]))
    (v : Nat) : Valid prog ((v :: visits) ++ [0]) ↔ v ∈ prog.leaving (stand visits) := by
  cases visits with
  | nil => exact Valid.cons_iff (b := 0) (rest := []) h v
  | cons b vs => exact Valid.cons_iff (b := b) (rest := vs ++ [0]) h v

theorem head_run (visits : List Nat) : (visits ++ [0]).head? = some (stand visits) := by
  cases visits <;> simp [stand]

theorem Valid.exists_visits {prog : Prog} {path : List Nat} (h : Valid prog path) :
    ∃ visits, path = visits ++ [0] := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | next _ _ ih =>
    obtain ⟨visits, hv⟩ := ih
    exact ⟨_ :: visits, by rw [hv]; rfl⟩

theorem spent_eq (cost : List Nat) (visits : List Nat) :
    Molint.Oracle.spent id cost visits = calls cost (visits ++ [0]) := by
  induction visits with
  | nil => simp [Molint.Oracle.spent, calls]
  | cons v rest ih =>
    simp only [Molint.Oracle.spent, ih, calls, List.cons_append, List.map_cons, List.sum_cons, id]
    omega

theorem Prog.mem_obs {prog : Prog} {visits : List Nat} {v : PV} :
    v ∈ prog.obs visits ↔
      stand visits = prog.ret ∧ prog.valueAt (visits ++ [0]) prog.pos = some v := by
  unfold Prog.obs
  by_cases h : stand visits = prog.ret
  · simp [h]
  · simp [h]

/-- **The oracle's statement**: a value is listed exactly when some run within
the budget reads it at the load. -/
theorem Prog.runs_iff {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) (v : PV) :
    v ∈ (prog.runs cost budget fuel).1 ↔
      ∃ path, Valid prog path ∧ calls cost path ≤ budget ∧ path.head? = some prog.ret ∧
        prog.valueAt path prog.pos = some v := by
  unfold Prog.runs at hcut ⊢
  rw [Molint.Oracle.runs_iff stand id prog.leaving cost budget prog.obs fuel
    (fun visits => Valid prog (visits ++ [0])) Valid.start
    (fun p v h => Valid.tail (by simp) h) (fun p v h => Prog.run_cons_iff h v) hcut]
  constructor
  · rintro ⟨visits, hv, hs, ho⟩
    rw [Prog.mem_obs] at ho
    refine ⟨visits ++ [0], hv, ?_, ?_, ho.2⟩
    · rw [← spent_eq]; exact hs
    · rw [head_run, ho.1]
  · rintro ⟨path, hv, hs, hh, hval⟩
    obtain ⟨visits, rfl⟩ := hv.exists_visits
    refine ⟨visits, hv, ?_, ?_⟩
    · rw [spent_eq]; exact hs
    · rw [Prog.mem_obs]
      rw [head_run] at hh
      exact ⟨Option.some.inj hh, hval⟩

/-- **The oracle's values are `Prog.Returns`**: some run within the budget
loads a nil value that the rule reports exactly when the search lists such a
value. -/
theorem Prog.runs_iff_returns {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) :
    (∃ path, prog.Returns path ∧ calls cost path ≤ budget) ↔
      ∃ v ∈ (prog.runs cost budget fuel).1, v.reportable = true := by
  constructor
  · rintro ⟨path, ⟨hv, hh, v, hval, hrep⟩, hs⟩
    exact ⟨v, (Prog.runs_iff hcut v).mpr ⟨path, hv, hs, hh, hval⟩, hrep⟩
  · rintro ⟨v, h, hrep⟩
    obtain ⟨path, hv, hs, hh, hval⟩ := (Prog.runs_iff hcut v).mp h
    exact ⟨path, ⟨hv, hh, v, hval, hrep⟩, hs⟩

/-- **A listed value that the rule reports is a report**, for a followed
variable. -/
theorem Prog.reports_of_runs {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hwf : prog.wf = true) (hf : prog.followed = true)
    (hcut : (prog.runs cost budget fuel).2 = false)
    (h : ∃ v ∈ (prog.runs cost budget fuel).1, v.reportable = true) :
    prog.reports = true := by
  obtain ⟨path, hr, _⟩ := (Prog.runs_iff_returns hcut).mpr h
  exact Prog.reports_complete hwf hf hr

end Molint.LocalStore
