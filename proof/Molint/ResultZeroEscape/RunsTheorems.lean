import Molint.ResultZeroEscape.Runs
import Molint.ResultZeroEscape.Theorems
import Molint.Oracle.Walk

/-!
# The list of states is the set of states the runs read

`Prog.runs_iff`: a state is listed at a read exactly when some run within the
budget has `r` in it there, when the search was not cut.
`Prog.runs_iff_returns`: the state that the rule reports (`St.reads`) is
among them exactly when some run within the budget reads it.
`Prog.reports_of_runs`: a listed state of that kind means the rule reports the
store.
-/

namespace Molint.ResultZeroEscape

theorem mem_exec {sl : Slot} {op : Op} {s t : St} : t ∈ op.exec sl s ↔ Exec sl op s t := by
  cases op with
  | plain => simp only [Op.exec, List.mem_singleton]; exact ⟨fun h => h ▸ .plain, fun h => by cases h; rfl⟩
  | read => simp only [Op.exec, List.mem_singleton]; exact ⟨fun h => h ▸ .read, fun h => by cases h; rfl⟩
  | hold => simp only [Op.exec, List.mem_singleton]; exact ⟨fun h => h ▸ .hold, fun h => by cases h; rfl⟩
  | alloc => simp only [Op.exec, List.mem_singleton]; exact ⟨fun h => h ▸ .alloc, fun h => by cases h; rfl⟩
  | store z => simp only [Op.exec, List.mem_singleton]; exact ⟨fun h => h ▸ .store z, fun h => by cases h; rfl⟩
  | call =>
    obtain ⟨o, zr, sr, so, qu⟩ := s
    constructor
    · intro h
      simp only [Op.exec, List.mem_cons] at h
      rcases h with rfl | h
      · exact .callKeep
      · by_cases ho : o = true
        · subst ho
          simp only [↓reduceIte, List.mem_map] at h
          obtain ⟨z, _, rfl⟩ := h
          exact .callWrite z rfl
        · simp only [ho, Bool.false_eq_true, ↓reduceIte] at h
          simp at h
    · intro h
      cases h with
      | callKeep => simp [Op.exec]
      | callWrite z ho =>
        have ho' : o = true := ho
        simp [Op.exec, ho']
  | pass =>
    constructor
    · intro h
      simp only [Op.exec, List.mem_cons, List.mem_map] at h
      rcases h with rfl | ⟨z, _, rfl⟩
      · exact .passKeep
      · exact .passWrite z
    · intro h
      cases h with
      | passKeep => simp [Op.exec]
      | passWrite z => simp [Op.exec]

theorem Prog.mem_nexts {prog : Prog} {p q : Slot} : q ∈ prog.nexts p ↔ Next prog p q := by
  obtain ⟨b, i⟩ := p
  unfold Prog.nexts
  simp only
  by_cases h1 : i < prog.len b
  · simp only [h1, ↓reduceIte, List.mem_singleton]
    constructor
    · rintro rfl
      exact .inBlock h1
    · intro h
      cases h with
      | inBlock => rfl
      | jump => exact absurd h1 (Nat.lt_irrefl _)
  · by_cases h2 : i = prog.len b
    · subst h2
      simp only [h1, ↓reduceIte, List.mem_map]
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact .jump (Prog.mem_succs.mp hc)
      · intro h
        cases h with
        | inBlock hi => exact absurd hi h1
        | @jump _ c hc => exact ⟨c, Prog.mem_succs.mpr hc, rfl⟩
    · simp only [h1, h2, ↓reduceIte]
      constructor
      · intro h
        simp at h
      · intro h
        cases h with
        | inBlock hi => exact absurd hi h1
        | jump => exact absurd rfl h2

theorem runs_append {prog : Prog} : ∀ {ps qs : List Slot} {s s' s'' : St},
    Runs prog ps s s' → Runs prog qs s' s'' → Runs prog (ps ++ qs) s s''
  | _, _, _, _, _, .nil, h => h
  | _, _, _, _, _, .cons hx hr, h => .cons hx (runs_append hr h)

theorem along_snoc {prog : Prog} : ∀ {ps : List Slot} {a p q : Slot},
    Along prog a (ps ++ [p]) q → Along prog a ps p ∧ Next prog p q
  | [], a, p, q, h => by
    cases h with
    | cons hn h' =>
      cases h' with
      | nil => exact ⟨.nil, hn⟩
  | x :: xs, a, p, q, h => by
    cases h with
    | cons hn h' =>
      obtain ⟨h1, h2⟩ := along_snoc h'
      exact ⟨.cons hn h1, h2⟩

theorem calls_append (cost : List (List Nat)) (ps qs : List Slot) :
    calls cost (ps ++ qs) = calls cost ps + calls cost qs := by
  simp [calls, List.sum_append]

/-- A run within the budget reaches its state. -/
theorem Prog.reachable_of_run {prog : Prog} {cost : List (List Nat)} {budget : Nat} :
    ∀ (ps : List Slot) (q : Slot) (s : St), Along prog (0, 0) ps q → Runs prog ps St.init s →
      calls cost ps ≤ budget →
      Molint.Oracle.Reachable Prog.start (prog.succ cost budget) (q, s, calls cost ps) := by
  intro ps
  induction ps using Molint.Oracle.snoc_induction with
  | nil =>
    intro q s hps hrun _
    cases hps
    cases hrun
    exact .init
  | snoc ps p ih =>
    intro q s hps hrun hb
    obtain ⟨hps', hn⟩ := along_snoc hps
    obtain ⟨s1, hr1, hr2⟩ := runs_split hrun
    cases hr2 with
    | cons hx hr3 =>
      cases hr3
      rw [calls_append] at hb ⊢
      have hb' : calls cost ps ≤ budget := Nat.le_trans (Nat.le_add_right _ _) hb
      refine .step (ih _ _ hps' hr1 hb') ?_
      simp only [Prog.succ]
      have hle : calls cost ps + costAt cost p ≤ budget := by simpa [calls] using hb
      simp only [hle, ite_true, List.mem_flatMap, List.mem_map]
      exact ⟨_, mem_exec.mpr hx, q, Prog.mem_nexts.mpr hn, by simp [calls]⟩

/-- **A state is reachable exactly when some run within the budget is in it.** -/
theorem Prog.reachable_iff {prog : Prog} {cost : List (List Nat)} {budget : Nat}
    (q : Slot) (s : St) (k : Nat) :
    Molint.Oracle.Reachable Prog.start (prog.succ cost budget) (q, s, k) ↔
      ∃ ps, Along prog (0, 0) ps q ∧ Runs prog ps St.init s ∧ calls cost ps = k ∧ k ≤ budget := by
  constructor
  · intro h
    generalize hx : (q, s, k) = x at h
    induction h generalizing q s k with
    | init =>
      simp only [Prog.start, Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl, rfl⟩ := hx
      exact ⟨[], .nil, .nil, rfl, Nat.zero_le _⟩
    | @step y t _ ht ih =>
      subst hx
      obtain ⟨p, st, k0⟩ := y
      obtain ⟨ps, hps, hrun, hc, hb⟩ := ih p st k0 rfl
      simp only [Prog.succ] at ht
      split at ht
      · rename_i hle
        simp only [List.mem_flatMap, List.mem_map] at ht
        obtain ⟨t', ht', q', hq', htq⟩ := ht
        simp only [Prod.mk.injEq] at htq
        obtain ⟨rfl, rfl, rfl⟩ := htq
        refine ⟨ps ++ [p], along_append hps (.cons (Prog.mem_nexts.mp hq') .nil),
          runs_append hrun (.cons (mem_exec.mp ht') .nil), ?_, hle⟩
        rw [calls_append, hc]
        simp [calls]
      · simp at ht
  · rintro ⟨ps, hps, hrun, hc, hb⟩
    subst hc
    exact Prog.reachable_of_run ps q s hps hrun hb

theorem mem_readAll {prog : Prog} {states : List State} {rd : Slot} {z : Bool}
    {src : Option Slot} {so q : Bool} :
    (rd, z, src, so, q) ∈ readAll prog states ↔
      prog.opAt rd = .read ∧ ∃ s k, (rd, s, k) ∈ states ∧
        s.zero = z ∧ s.src = src ∧ s.srcOut = so ∧ s.quiet = q := by
  simp only [readAll, List.mem_eraseDups, List.mem_filterMap]
  constructor
  · rintro ⟨⟨p, s, k⟩, hm, h⟩
    by_cases hp : prog.opAt p = .read
    · simp only [hp, ite_true, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨hp, s, k, hm, rfl, rfl, rfl, rfl⟩
    · simp [hp] at h
  · rintro ⟨hp, s, k, hm, rfl, rfl, rfl, rfl⟩
    exact ⟨(rd, s, k), hm, by simp [hp]⟩

/-- **The oracle's statement**: a state of `r` is listed at a read exactly when
some run within the budget reaches the read with `r` in it. A search that was
cut says nothing, and the test fails on it. -/
theorem Prog.runs_iff {prog : Prog} {cost : List (List Nat)} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) (rd : Slot) (z : Bool)
    (src : Option Slot) (so q : Bool) :
    (rd, z, src, so, q) ∈ (prog.runs cost budget fuel).1 ↔
      prog.opAt rd = .read ∧ ∃ ps s, Along prog (0, 0) ps rd ∧ calls cost ps ≤ budget ∧
        Runs prog ps St.init s ∧ s.zero = z ∧ s.src = src ∧ s.srcOut = so ∧ s.quiet = q := by
  simp only [Prog.runs, Bool.not_eq_false'] at hcut ⊢
  rw [mem_readAll]
  constructor
  · rintro ⟨hrd, s, k, hm, h1, h2, h3, h4⟩
    have hr := Molint.Oracle.search_sound _ _ fuel _ (Std.HashSet.mem_toList.mp hm)
    obtain ⟨ps, hps, hrun, hc, hb⟩ := (Prog.reachable_iff rd s k).mp hr
    exact ⟨hrd, ps, s, hps, hc ▸ hb, hrun, h1, h2, h3, h4⟩
  · rintro ⟨hrd, ps, s, hps, hb, hrun, h1, h2, h3, h4⟩
    refine ⟨hrd, s, calls cost ps, Std.HashSet.mem_toList.mpr ?_, h1, h2, h3, h4⟩
    exact Molint.Oracle.search_complete _ _ fuel hcut _
      ((Prog.reachable_iff rd s _).mpr ⟨ps, hps, hrun, rfl, hb⟩)

/-- **The oracle's states are the rule's**: some run within the budget reads
the zero that the store at `st` wrote, with the address out when it ran and no
code since, exactly when the search lists that state at some read. -/
theorem Prog.runs_iff_returns {prog : Prog} {cost : List (List Nat)} {budget fuel : Nat}
    (hcut : (prog.runs cost budget fuel).2 = false) (st : Slot) :
    (∃ rd ps s, prog.opAt rd = .read ∧ Along prog (0, 0) ps rd ∧ calls cost ps ≤ budget ∧
        Runs prog ps St.init s ∧ s.reads st) ↔
      ∃ rd, (rd, true, some st, true, true) ∈ (prog.runs cost budget fuel).1 := by
  constructor
  · rintro ⟨rd, ps, s, hrd, hps, hb, hrun, hz, hsrc, hso, hq⟩
    exact ⟨rd, (Prog.runs_iff hcut rd true (some st) true true).mpr
      ⟨hrd, ps, s, hps, hb, hrun, hz, hsrc, hso, hq⟩⟩
  · rintro ⟨rd, h⟩
    obtain ⟨hrd, ps, s, hps, hb, hrun, hz, hsrc, hso, hq⟩ := (Prog.runs_iff hcut rd _ _ _ _).mp h
    exact ⟨rd, ps, s, hrd, hps, hb, hrun, hz, hsrc, hso, hq⟩

/-- **A listed state that the rule reports is a report**: a read in the list
of the store's zero, with the address out and no code since, means `reports`
holds of the store. -/
theorem Prog.reports_of_runs {prog : Prog} {cost : List (List Nat)} {budget fuel : Nat}
    (hwf : prog.wf = true) (hcut : (prog.runs cost budget fuel).2 = false) {b i : Nat}
    (h : ∃ rd, (rd, true, some (b, i), true, true) ∈ (prog.runs cost budget fuel).1) :
    prog.reports b i = true := by
  obtain ⟨rd, ps, s, hrd, hps, _, hrun, hs⟩ := (Prog.runs_iff_returns hcut (b, i)).mpr h
  exact (prog.reports_iff hwf).mpr ⟨rd, ps, hrd, hps, s, hrun, hs⟩

end Molint.ResultZeroEscape
