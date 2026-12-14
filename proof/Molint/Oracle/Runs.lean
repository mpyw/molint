import Molint.Oracle.Walk

/-!
# The runs of a graph within a budget of calls

A model of the oracle says what a *run* is: a list of visits, the latest
first, that is a walk of the graph. The generated programs call functions
whose value the analyzer cannot see (`cond()`, `f()`, ...), and the real
oracle (`internal/oracle_*_lean_test.go`) takes every choice of those calls
that fits a budget. `cost b` is how many such calls block `b` makes. A run
is *within the budget* when the blocks it visited make at most `budget`
calls, so the model lists the same runs as the real execution.

`runs` is `Molint.Oracle.walk` over the visits that keep a run valid and
within the budget. A model proves two facts of its own `Valid`, and gets the
set of values its runs give from `runs_iff`:

* `hv_tail`: dropping the latest visit of a valid run leaves a valid run;
* `hv_cons`: a visit extends a valid run exactly when it is one of the
  visits that leave the block the run stands in.
-/

namespace Molint.Oracle

variable {V O : Type} [DecidableEq O]

/-- The calls the blocks of a run make, counting every visit. The entry
block is visited first, with no edge. -/
def spent (blk : V → Nat) (cost : List Nat) : List V → Nat
  | [] => cost.getD 0 0
  | v :: rest => spent blk cost rest + cost.getD (blk v) 0

theorem spent_suffix (blk : V → Nat) (cost : List Nat) (ext path : List V) :
    spent blk cost path ≤ spent blk cost (ext ++ path) := by
  induction ext with
  | nil => exact Nat.le_refl _
  | cons w ext ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

/-- The values `rec` reads from the runs within the budget, and whether the
search was cut. `here` is the block a run stands in, and `leaving b` the
visits that leave block `b`. -/
def runs (here : List V → Nat) (blk : V → Nat) (leaving : Nat → List V) (cost : List Nat)
    (budget : Nat) (rec : List V → List O) (fuel : Nat) : List O × Bool :=
  if spent blk cost [] ≤ budget then
    walk (fun path => (leaving (here path)).filter fun v => decide (spent blk cost (v :: path) ≤ budget))
      rec fuel []
  else ([], false)

/-- **The search lists exactly what the runs within the budget give**, when
it was not cut. A search that was cut says nothing, and the tests fail on
it. -/
theorem runs_iff (here : List V → Nat) (blk : V → Nat) (leaving : Nat → List V)
    (cost : List Nat) (budget : Nat) (rec : List V → List O) (fuel : Nat)
    (Valid : List V → Prop) (hnil : Valid [])
    (hv_tail : ∀ p v, Valid (v :: p) → Valid p)
    (hv_cons : ∀ p v, Valid p → (Valid (v :: p) ↔ v ∈ leaving (here p)))
    (hcut : (runs here blk leaving cost budget rec fuel).2 = false) (o : O) :
    o ∈ (runs here blk leaving cost budget rec fuel).1 ↔
      ∃ path, Valid path ∧ spent blk cost path ≤ budget ∧ o ∈ rec path := by
  by_cases hb : spent blk cost [] ≤ budget
  · simp only [runs, hb, ite_true] at hcut ⊢
    let ok : List V → Prop := fun p => Valid p ∧ spent blk cost p ≤ budget
    have hpre : ∀ path v, ok (v :: path) → ok path := fun path v h =>
      ⟨hv_tail path v h.1, Nat.le_trans (Nat.le_add_right _ _) h.2⟩
    have hext : ∀ path v, ok path → (v ∈ (leaving (here path)).filter
        (fun v => decide (spent blk cost (v :: path) ≤ budget)) ↔ ok (v :: path)) := by
      intro path v hok
      simp only [List.mem_filter, decide_eq_true_eq, ok]
      rw [hv_cons path v hok.1]
    constructor
    · intro h
      obtain ⟨q, hq, hoq⟩ := walk_sound ok _ rec
        (fun path v hok hv => (hext path v hok).mp hv) fuel [] ⟨hnil, hb⟩ o h
      exact ⟨q, hq.1, hq.2, hoq⟩
    · rintro ⟨path, hv, hs, ho⟩
      have := walk_complete ok _ rec hpre hext fuel [] hcut path (by simpa using (⟨hv, hs⟩ : ok path))
      exact this o (by simpa using ho)
  · simp only [runs, hb, ite_false]
    constructor
    · intro h
      simp at h
    · rintro ⟨path, _, hs, _⟩
      have := spent_suffix blk cost path []
      simp only [List.append_nil] at this
      exact absurd (Nat.le_trans this hs) hb

end Molint.Oracle
