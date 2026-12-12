import Molint.NilValue.Run
import Molint.Oracle.Reach

/-!
# The values a function can hand back

`Run.lean` says what one run gives at a use. The oracle (`internal/oracle_nilvalue_lean_test.go`)
holds that to real executions, so it needs the whole set: every value some
run gives at each use. This file lists them, and proves that the list is
the set, not a guess at it: a value is listed exactly when a run gives it
(`Prog.walk_sound`, `Prog.walk_complete`, `Prog.walk_iff_returns`).

## A budget of calls

A real execution of a function that loops has no end, and a run of the
graph has none either. The two meet at a budget. Each block makes some calls
whose value the analyzer cannot see (`cond()`, `f()`: the oracle makes each
a choice), and a run is counted by the calls it makes. `cost b` is how many
calls block `b` makes, as `ssa.Call` instructions that the test reads from
the real SSA, and a run is *within budget* when its blocks' calls add to at
most `budget`. The oracle runs every function on every sequence of choices
that fits the same budget. So a run that the model has and no execution
has, or the other way round, is a difference of the two, not of a bound.

## What is searched

A run is a long list of visits, and the runs of a function that loops are
too many to list one by one. What a run still has to do depends on the block
it stands in, the value of each φ-node, and the calls it has made, so the
search (`Molint.Oracle.search`, `Oracle/Reach.lean`) lists these states and
each once. `Prog.runs` reads the values of the uses off the states in the
block of each. It also says whether it was `cut`: the search ran out of fuel
with states still to follow. A cut search proves nothing of what it did not
reach, so the test fails on it. A search with no cut found every state a run
within budget can reach, which `Prog.runs_iff` proves.
-/

namespace Molint.NilValue

/-- A use of a value: the block it is in, the value it reads, and the check
at the site. -/
structure Use where
  ret : Nat
  v : Val
  check : Check
  deriving Repr

/-- What the use `u` reads in the run `path`. -/
def Prog.useAt (prog : Prog) (u : Use) (path : List Visit) : Option PV :=
  (evalV prog path u.v).bind u.check.apply

theorem Prog.useValue_eq (prog : Prog) (path : List Visit) :
    prog.useValue path = prog.useAt ⟨prog.ret, prog.retV, prog.retCheck⟩ path := rfl

/-- The calls the blocks of a run make, counting every visit. The entry
block is visited first, with no edge. -/
def spent (cost : List Nat) : List Visit → Nat
  | [] => cost.getD 0 0
  | v :: rest => spent cost rest + cost.getD v.blk 0

/-- The visits that leave block `b`: the `k`-th edge of block `c` comes
from `b`. -/
def Prog.leaving (prog : Prog) (b : Nat) : List Visit :=
  (List.range prog.n).flatMap fun c =>
    (List.range (prog.predsOf c).length).filterMap fun k =>
      if (prog.predsOf c)[k]? = some b then some ⟨c, k⟩ else none

deriving instance Hashable for PV

/-- What the future of a run depends on: the block it stands in, the value
of each φ-node, and the calls made. -/
abbrev State := Nat × List (Option PV) × Nat

/-- The value of a reference, from the values of the φ-nodes. -/
def Val.read (env : List (Option PV)) : Val → Option PV
  | .bad => some .bad
  | .built => some .good
  | .out => some .unknown
  | .phi j => env.getD j none

/-- The value of each φ-node of a run, in order. -/
def Prog.env (prog : Prog) (path : List Visit) : List (Option PV) :=
  (List.range prog.phis.length).map fun z => evalV prog path (.phi z)

/-- The value of each φ-node after entering a block by an edge, from the
values before: the operand of the edge, read before the visit, then the check
on the edge. -/
def Prog.stepEnv (prog : Prog) (env : List (Option PV)) (v : Visit) : List (Option PV) :=
  (List.range prog.phis.length).map fun z =>
    match prog.phis[z]? with
    | some ph =>
      if v.blk = ph.blk then
        match ph.ops[v.k]? with
        | some op => (Val.read env op.val).bind op.check.apply
        | none => none
      else env.getD z none
    | none => none

/-- The state of a run. -/
def Prog.key (prog : Prog) (cost : List Nat) (path : List Visit) : State :=
  (here path, prog.env path, spent cost path)

/-- What the use `u` reads in a state. -/
def Use.read (u : Use) (s : State) : Option PV := (Val.read s.2.1 u.v).bind u.check.apply

/-- The states that follow `s` within the budget. -/
def Prog.succ (prog : Prog) (cost : List Nat) (budget : Nat) (s : State) : List State :=
  (prog.leaving s.1).filterMap fun v =>
    if s.2.2 + cost.getD v.blk 0 ≤ budget then
      some (v.blk, prog.stepEnv s.2.1 v, s.2.2 + cost.getD v.blk 0)
    else none

/-- The state of the empty run, which stands in the entry block. -/
def Prog.start (prog : Prog) (cost : List Nat) : State :=
  (0, (List.range prog.phis.length).map fun _ => none, cost.getD 0 0)

/-- The values the uses read in the states found, as `(index of the use,
value)`. -/
def readAll (uses : List Use) (states : List State) : List (Nat × PV) :=
  (states.flatMap fun s => uses.zipIdx.filterMap fun (u, i) =>
    if s.1 = u.ret then (u.read s).map fun pv => (i, pv) else none).eraseDups

/-- All the values the uses can read in a run within budget, and whether the
search was cut. -/
def Prog.runs (prog : Prog) (cost : List Nat) (budget : Nat) (uses : List Use) (fuel : Nat) :
    List (Nat × PV) × Bool :=
  if spent cost [] ≤ budget then
    let r := Oracle.search (prog.start cost) (prog.succ cost budget) fuel
    (readAll uses r.1.toList, !r.2)
  else ([], false)

/-! ### What the search finds is exactly the runs -/

theorem spent_suffix (cost : List Nat) (ext path : List Visit) :
    spent cost path ≤ spent cost (ext ++ path) := by
  induction ext with
  | nil => exact Nat.le_refl _
  | cons w ext ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem Valid.tail {prog : Prog} {v : Visit} {rest : List Visit}
    (h : Valid prog (v :: rest)) : Valid prog rest := by
  cases h with
  | cons h _ => exact h

theorem Prog.mem_leaving {prog : Prog} {b : Nat} {v : Visit} :
    v ∈ prog.leaving b ↔ (prog.predsOf v.blk)[v.k]? = some b := by
  simp only [Prog.leaving, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨c, _, k, _, h⟩
    split at h
    · cases h; assumption
    · cases h
  · intro h
    have hk : v.k < (prog.predsOf v.blk).length := (List.getElem?_eq_some_iff.mp h).1
    have hc : v.blk < prog.n := by
      cases Nat.lt_or_ge v.blk prog.n with
      | inl hlt => exact hlt
      | inr hge =>
        have : prog.predsOf v.blk = [] := by
          simp [Prog.predsOf, List.getElem?_eq_none hge]
        simp [this] at hk
    exact ⟨v.blk, hc, v.k, hk, by simp [h]⟩

theorem evalV_read (prog : Prog) (path : List Visit) (r : Val) :
    evalV prog path r = Val.read (prog.env path) r := by
  cases r with
  | bad => cases path <;> rfl
  | built => cases path <;> rfl
  | out => cases path <;> rfl
  | phi j =>
    simp only [Val.read, Prog.env, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hj : j < prog.phis.length
    · simp [hj]
    · have : prog.phis[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
      cases path with
      | nil => simp [hj, evalV]
      | cons v rest => simp [hj, evalV, this]

theorem Prog.env_cons (prog : Prog) (v : Visit) (rest : List Visit) :
    prog.env (v :: rest) = prog.stepEnv (prog.env rest) v := by
  rw [show prog.env (v :: rest) =
      (List.range prog.phis.length).map fun z => evalV prog (v :: rest) (.phi z) from rfl]
  unfold Prog.stepEnv
  apply List.map_congr_left
  intro z hz
  cases hph : prog.phis[z]? with
  | none => simp [evalV, hph]
  | some ph =>
    simp only [evalV, hph]
    by_cases hb : v.blk = ph.blk
    · simp only [hb, ite_true]
      cases hop : ph.ops[v.k]? with
      | none => rfl
      | some op => simp only [evalV_read]
    · simp only [hb, ite_false]
      rw [evalV_read]
      rfl

theorem Prog.env_nil (prog : Prog) :
    prog.env [] = (List.range prog.phis.length).map fun _ => none := by
  simp [Prog.env, evalV]

theorem Prog.key_nil (prog : Prog) (cost : List Nat) : prog.key cost [] = prog.start cost := by
  simp [Prog.key, Prog.start, Prog.env_nil, here, spent]

theorem Prog.key_cons (prog : Prog) (cost : List Nat) (v : Visit) (rest : List Visit) :
    prog.key cost (v :: rest) =
      (v.blk, prog.stepEnv (prog.env rest) v, spent cost rest + cost.getD v.blk 0) := by
  simp [Prog.key, Prog.env_cons, here, spent]

/-- A run within budget. -/
def Prog.Ok (prog : Prog) (cost : List Nat) (budget : Nat) (path : List Visit) : Prop :=
  Valid prog path ∧ spent cost path ≤ budget

/-- **A state is reachable exactly when some run within budget is in it.** -/
theorem Prog.reachable_iff {prog : Prog} {cost : List Nat} {budget : Nat}
    (hb : spent cost [] ≤ budget) (s : State) :
    Oracle.Reachable (prog.start cost) (prog.succ cost budget) s ↔
      ∃ path, prog.Ok cost budget path ∧ prog.key cost path = s := by
  constructor
  · intro h
    induction h with
    | init => exact ⟨[], ⟨.nil, hb⟩, Prog.key_nil prog cost⟩
    | @step s t _ ht ih =>
      obtain ⟨p, ⟨hv, hs⟩, rfl⟩ := ih
      simp only [Prog.succ, List.mem_filterMap] at ht
      obtain ⟨v, hv', hit⟩ := ht
      split at hit
      · rename_i hle
        cases hit
        refine ⟨v :: p, ⟨.cons hv (Prog.mem_leaving.mp hv'), ?_⟩, ?_⟩
        · simpa [spent, Prog.key] using hle
        · rw [Prog.key_cons]
          simp [Prog.key]
      · cases hit
  · rintro ⟨path, hok, rfl⟩
    obtain ⟨hv, hs⟩ := hok
    induction path with
    | nil => rw [Prog.key_nil]; exact .init
    | cons v p ih =>
      have ih' := ih hv.tail (Nat.le_trans (Nat.le_add_right _ _) hs)
      refine .step ih' ?_
      simp only [Prog.succ, List.mem_filterMap]
      cases hv with
      | cons _ hedge =>
        refine ⟨v, Prog.mem_leaving.mpr (by simpa [Prog.key] using hedge), ?_⟩
        have hle : spent cost p + cost.getD v.blk 0 ≤ budget := hs
        simp only [Prog.key, hle, ite_true]
        simp [Prog.env_cons, here, spent]

theorem Use.read_key (prog : Prog) (cost : List Nat) (u : Use) (path : List Visit) :
    u.read (prog.key cost path) = prog.useAt u path := by
  simp [Use.read, Prog.useAt, Prog.key, evalV_read]

theorem mem_readAll {uses : List Use} {states : List State} {i : Nat} {pv : PV} :
    (i, pv) ∈ readAll uses states ↔
      ∃ s ∈ states, ∃ u : Use, uses[i]? = some u ∧ s.1 = u.ret ∧ u.read s = some pv := by
  simp only [readAll, List.mem_eraseDups, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨s, hs, ⟨u, j⟩, hz, h⟩
    rw [List.mem_zipIdx_iff_getElem?] at hz
    split at h
    · rename_i hh
      cases hu : u.read s with
      | none => simp [hu] at h
      | some w =>
        simp only [hu, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨s, hs, u, hz, hh, hu⟩
    · cases h
  · rintro ⟨s, hs, u, hu, hh, hv⟩
    exact ⟨s, hs, ⟨u, i⟩, List.mem_zipIdx_iff_getElem?.mpr hu, by simp [hh, hv]⟩

/-- **The oracle's statement**: a value is listed at the use of `prog`
exactly when some run within budget gives it there. A search that was cut
says nothing, and the test fails on it. -/
theorem Prog.runs_iff {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget [⟨prog.ret, prog.retV, prog.retCheck⟩] fuel).2 = false)
    (pv : PV) :
    (0, pv) ∈ (prog.runs cost budget [⟨prog.ret, prog.retV, prog.retCheck⟩] fuel).1 ↔
      ∃ path, Valid prog path ∧ spent cost path ≤ budget ∧ here path = prog.ret ∧
        prog.useValue path = some pv := by
  by_cases hb : spent cost [] ≤ budget
  · simp only [Prog.runs, hb, ite_true, Bool.not_eq_false'] at hcut ⊢
    rw [mem_readAll]
    constructor
    · rintro ⟨s, hs, u, hu, hh, hval⟩
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hu
      subst hu
      have hs' := (Oracle.search_sound _ _ fuel s (Std.HashSet.mem_toList.mp hs))
      obtain ⟨path, ⟨hv, hsp⟩, rfl⟩ := (Prog.reachable_iff hb s).mp hs'
      exact ⟨path, hv, hsp, hh, by rw [Prog.useValue_eq, ← Use.read_key prog cost]; exact hval⟩
    · rintro ⟨path, hv, hsp, hh, hval⟩
      refine ⟨prog.key cost path, Std.HashSet.mem_toList.mpr ?_, _, rfl, hh, ?_⟩
      · exact Oracle.search_complete _ _ fuel (by simpa using hcut) _
          ((Prog.reachable_iff hb _).mpr ⟨path, ⟨hv, hsp⟩, rfl⟩)
      · rw [Use.read_key]; exact hval
  · simp only [Prog.runs, hb, ite_false]
    constructor
    · intro h
      simp at h
    · rintro ⟨path, _, hs, _⟩
      have := spent_suffix cost path []
      simp only [List.append_nil] at this
      exact absurd (Nat.le_trans this hs) hb

/-- **The oracle's values are `Prog.Returns`**: some run within budget
returns a bad value that the rule reports exactly when the search lists one. -/
theorem Prog.runs_iff_returns {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget [⟨prog.ret, prog.retV, prog.retCheck⟩] fuel).2 = false) :
    (∃ path, prog.Returns path ∧ spent cost path ≤ budget) ↔
      ∃ pv, (0, pv) ∈ (prog.runs cost budget [⟨prog.ret, prog.retV, prog.retCheck⟩] fuel).1 ∧
        pv.reportable = true := by
  constructor
  · rintro ⟨path, ⟨hv, hh, w, hw, hr⟩, hs⟩
    exact ⟨w, (Prog.runs_iff hcut w).mpr ⟨path, hv, hs, hh, hw⟩, hr⟩
  · rintro ⟨pv, h, hr⟩
    obtain ⟨path, hv, hs, hh, hval⟩ := (Prog.runs_iff hcut pv).mp h
    exact ⟨path, ⟨hv, hh, pv, hval, hr⟩, hs⟩

end Molint.NilValue
