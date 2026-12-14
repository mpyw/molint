import Molint.Pairing.Run
import Molint.Oracle.Runs

/-!
# What the runs of the pairing model return

`Prog.Returns` (`Run.lean`) says that some run returns a nil pointer that
the rule reports, with the bad constant beside it. The oracle holds this run
semantics to real executions of the generated function, so it needs more
than a yes: the pairs of values that each run gives at the return, whatever
they are. `Prog.runs` lists them for the runs within a budget of calls
(`Molint.Oracle.runs`), and `Prog.runs_iff_returns` says that the one pair
`Returns` asks for is among them exactly when `Returns` holds of a run
within the budget.
-/

namespace Molint.Pairing

/-- The names the JSON of the oracle gives the values. -/
def PV.name : PV → String
  | .nilC => "nilC"
  | .nilChecked => "nilChecked"
  | .nonNil => "nonNil"
  | .unknown => "unknown"

def SV.name : SV → String
  | .bad => "bad"
  | .good => "good"
  | .unknown => "unknown"

/-- The visits that leave block `b`: the `k`-th edge of block `c` comes from
`b`. -/
def Prog.leaving (prog : Prog) (b : Nat) : List Visit :=
  (List.range prog.n).flatMap fun c =>
    (List.range (prog.edges c).length).filterMap fun k =>
      if ((prog.edges c)[k]?.map Edge.pred) == some b then some ⟨c, k⟩ else none

theorem Prog.mem_leaving {prog : Prog} {b : Nat} {v : Visit} :
    v ∈ prog.leaving b ↔ ∃ e, (prog.edges v.blk)[v.k]? = some e ∧ e.pred = b := by
  simp only [Prog.leaving, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨c, _, k, _, h⟩
    split at h
    · rename_i hc
      cases h
      simp only [beq_iff_eq, Option.map_eq_some_iff] at hc
      obtain ⟨e, he, hb⟩ := hc
      exact ⟨e, he, hb⟩
    · cases h
  · rintro ⟨e, he, hb⟩
    have hk : v.k < (prog.edges v.blk).length := (List.getElem?_eq_some_iff.mp he).1
    have hc : v.blk < prog.n := by
      cases Nat.lt_or_ge v.blk prog.n with
      | inl hlt => exact hlt
      | inr hge =>
        have : prog.edges v.blk = [] := by
          simp [Prog.edges, List.getElem?_eq_none hge]
        simp [this] at hk
    refine ⟨v.blk, hc, v.k, hk, ?_⟩
    simp [he, hb]

theorem Valid.tail {prog : Prog} {v : Visit} {rest : List Visit}
    (h : Valid prog (v :: rest)) : Valid prog rest := by
  cases h with
  | cons h _ => exact h

theorem Valid.cons_iff {prog : Prog} {rest : List Visit} (h : Valid prog rest) (v : Visit) :
    Valid prog (v :: rest) ↔ v ∈ prog.leaving (here rest) := by
  rw [Prog.mem_leaving]
  constructor
  · intro hv
    cases hv with
    | cons _ he => exact he
  · intro he
    exact .cons h he

/-- What a run gives at the return: the pointer and the second result, both
as the rule reads them (`Prog.Returns`). A run that a check stops, or that
is not at the return, gives nothing. -/
def Prog.obs (prog : Prog) (path : List Visit) : List (PV × SV) :=
  if here path = prog.ret then
    match Alt.eval prog path { ref := prog.retP, check := prog.retCheck, flag := false },
      evalS prog path prog.retS with
    | some p, some s => [(p, s)]
    | _, _ => []
  else []

/-- The pairs the runs within the budget give at the return, and whether the
search was cut. `cost b` is how many calls block `b` makes. -/
def Prog.runs (prog : Prog) (cost : List Nat) (budget fuel : Nat) : List (PV × SV) × Bool :=
  Molint.Oracle.runs here Visit.blk prog.leaving cost budget prog.obs fuel

theorem Prog.mem_obs {prog : Prog} {path : List Visit} {p : PV} {s : SV} :
    (p, s) ∈ prog.obs path ↔ here path = prog.ret ∧
      Alt.eval prog path { ref := prog.retP, check := prog.retCheck, flag := false } = some p ∧
      evalS prog path prog.retS = some s := by
  unfold Prog.obs
  split
  · rename_i hh
    cases h1 : Alt.eval prog path { ref := prog.retP, check := prog.retCheck, flag := false } <;>
    cases h2 : evalS prog path prog.retS <;> simp [hh, eq_comm]
  · rename_i hh
    simp [hh]

/-- **The oracle's statement**: a pair is listed exactly when some run within
the budget gives it at the return. -/
theorem Prog.runs_iff {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) (p : PV) (s : SV) :
    (p, s) ∈ (prog.runs cost budget fuel).1 ↔
      ∃ path, Valid prog path ∧ Molint.Oracle.spent Visit.blk cost path ≤ budget ∧
        here path = prog.ret ∧
        Alt.eval prog path { ref := prog.retP, check := prog.retCheck, flag := false } = some p ∧
        evalS prog path prog.retS = some s := by
  unfold Prog.runs at hcut ⊢
  rw [Molint.Oracle.runs_iff here Visit.blk prog.leaving cost budget prog.obs fuel (Valid prog)
    .nil (fun _ _ h => Valid.tail h) (fun p v h => Valid.cons_iff h v) hcut]
  simp only [Prog.mem_obs]

/-- **The oracle's pairs are `Prog.Returns`**: some run within the budget
returns a nil pointer that the rule reports with the bad constant beside it
exactly when the search lists such a pair. -/
theorem Prog.runs_iff_returns {prog : Prog} {cost : List Nat} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) :
    (∃ path, prog.Returns path ∧ Molint.Oracle.spent Visit.blk cost path ≤ budget) ↔
      ∃ p, (p, SV.bad) ∈ (prog.runs cost budget fuel).1 ∧ p.reportable = true := by
  constructor
  · rintro ⟨path, ⟨hv, hh, ⟨p, hp, hr⟩, hsv⟩, hs⟩
    exact ⟨p, (Prog.runs_iff hcut p .bad).mpr ⟨path, hv, hs, hh, hp, hsv⟩, hr⟩
  · rintro ⟨p, h, hr⟩
    obtain ⟨path, hv, hs, hh, hp, hsv⟩ := (Prog.runs_iff hcut p .bad).mp h
    exact ⟨path, ⟨hv, hh, ⟨p, hp, hr⟩, hsv⟩, hs⟩

end Molint.Pairing
