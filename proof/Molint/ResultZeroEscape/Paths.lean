import Molint.ResultZeroEscape.Search
import Molint.ResultZeroEscape.Run

/-!
# The rule as facts about paths

`Hit` says that the walk of `storesUntil` finds a store, and `EscBefore` that
`escapeBefore` holds, with no reference to the search that computes them.
`Prog.hits_iff` and `Prog.escapeBefore_iff` tie each to the rule. The rest
is what a step of a run does to each, which `Theorems.lean` uses.
-/

namespace Molint.ResultZeroEscape

/-! ## Slots -/

theorem Prog.opAt_lt {prog : Prog} {s : Slot} (h : prog.opAt s ≠ .plain) :
    s.2 < prog.len s.1 ∧ s.1 < prog.n := by
  have hlen : s.2 < prog.len s.1 := by
    refine Classical.byContradiction fun hl => h ?_
    simp [Prog.opAt, List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by simpa [Prog.len] using hl)]
  refine ⟨hlen, Classical.byContradiction fun hb => ?_⟩
  simp [Prog.len, Prog.ops, List.getElem?_eq_none (by simpa [Prog.n] using hb)] at hlen

theorem Prog.opAt_end (prog : Prog) (b : Nat) : prog.opAt (b, prog.len b) = .plain := by
  simp [Prog.opAt, List.getD_eq_getElem?_getD, Prog.len]

theorem Prog.lt_of_mem_preds {prog : Prog} {b c : Nat} (h : b ∈ prog.preds c) : c < prog.n := by
  refine Classical.byContradiction fun hc => ?_
  simp [Prog.preds, List.getElem?_eq_none (by simpa [Prog.n] using hc)] at h

theorem Prog.mem_slotsWhere {prog : Prog} {p : Op → Bool} (hp : p .plain = false) {s : Slot} :
    s ∈ prog.slotsWhere p ↔ p (prog.opAt s) = true := by
  constructor
  · intro h
    simp only [Prog.slotsWhere, List.mem_flatMap, List.mem_filterMap, List.mem_range] at h
    obtain ⟨b, _, i, _, hi⟩ := h
    by_cases hb : p (prog.opAt (b, i)) = true
    · simp only [hb, ite_true, Option.some.injEq] at hi
      subst hi
      exact hb
    · simp [hb] at hi
  · intro h
    have hne : prog.opAt s ≠ .plain := fun e => by simp [e, hp] at h
    obtain ⟨h1, h2⟩ := Prog.opAt_lt hne
    simp only [Prog.slotsWhere, List.mem_flatMap, List.mem_filterMap, List.mem_range]
    exact ⟨s.1, h2, s.2, h1, by simp [h]⟩

theorem Prog.mem_reads {prog : Prog} {s : Slot} : s ∈ prog.reads ↔ prog.opAt s = .read := by
  unfold Prog.reads
  rw [Prog.mem_slotsWhere (by decide)]
  simp

/-- The list `Main.lean` answers with is the stores `reports` accepts. -/
theorem Prog.mem_reported {prog : Prog} {s : Slot} :
    s ∈ prog.reported ↔ prog.reports s.1 s.2 = true := by
  simp only [Prog.reported, Prog.reports, List.mem_filter,
    Prog.mem_slotsWhere (p := fun o => o == .store true) (by decide)]
  simp only [List.contains_iff_mem, Bool.and_eq_true, beq_iff_eq, and_assoc]

theorem Prog.mem_succs {prog : Prog} {c d : Nat} : d ∈ prog.succs c ↔ c ∈ prog.preds d := by
  simp only [Prog.succs, List.mem_filter, List.mem_range, List.contains_iff_mem]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Prog.lt_of_mem_preds h, h⟩

theorem Prog.succs_lt {prog : Prog} {c d : Nat} (h : d ∈ prog.succs c) : d < prog.n :=
  Prog.lt_of_mem_preds (Prog.mem_succs.mp h)

/-! ## The walk -/

/-- `storesUntil` going back from index `e` of block `c` finds the store at
the slot: nothing on the way stores into `r` or stops. -/
inductive Hit (prog : Prog) : Nat → Nat → Slot → Prop where
  | here {c e i : Nat} : scan (prog.ops c) e = .store i → Hit prog c e (c, i)
  | back {c e p : Nat} {d : Slot} : scan (prog.ops c) e = .opened → p ∈ prog.preds c →
      Hit prog p (prog.len p) d → Hit prog c e d

theorem Prog.mem_openPreds {prog : Prog} {x y : Nat} :
    y ∈ prog.openPreds x ↔ scan (prog.ops x) (prog.len x) = .opened ∧ y ∈ prog.preds x := by
  unfold Prog.openPreds
  cases h : scan (prog.ops x) (prog.len x) <;> simp

theorem Prog.found_eq {prog : Prog} {q : Nat} {d : Slot} :
    prog.found q = some d ↔ ∃ i, d = (q, i) ∧ scan (prog.ops q) (prog.len q) = .store i := by
  unfold Prog.found
  cases h : scan (prog.ops q) (prog.len q) <;> simp [eq_comm]

/-- A walk that enters a block at its end, and finds a store, went through
blocks that neither stored nor stopped. -/
theorem Hit.entry {prog : Prog} {c e : Nat} {d : Slot} (h : Hit prog c e d) (he : e = prog.len c) :
    ∃ q i, d = (q, i) ∧ scan (prog.ops q) (prog.len q) = .store i ∧
      Star prog.openPreds c q := by
  induction h with
  | here hs =>
    subst he
    exact ⟨_, _, rfl, hs, .refl _⟩
  | back ho hp _ ih =>
    subst he
    obtain ⟨q, i, hd, hq, hst⟩ := ih rfl
    exact ⟨q, i, hd, hq, .head (Prog.mem_openPreds.mpr ⟨ho, hp⟩) hst⟩

theorem hit_of_star {prog : Prog} {p q i : Nat} (h : Star prog.openPreds p q)
    (hq : scan (prog.ops q) (prog.len q) = .store i) : Hit prog p (prog.len p) (q, i) := by
  induction h with
  | refl => exact .here hq
  | head hs _ ih =>
    obtain ⟨ho, hp⟩ := Prog.mem_openPreds.mp hs
    exact .back ho hp (ih hq)

theorem Prog.hits_iff (prog : Prog) (hl : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    {c e : Nat} {d : Slot} : d ∈ prog.hits c e ↔ Hit prog c e d := by
  constructor
  · intro h
    unfold Prog.hits at h
    cases hs : scan (prog.ops c) e with
    | stop => simp [hs] at h
    | alloc => simp [hs] at h
    | store i =>
      simp only [hs, List.mem_singleton] at h
      subst h
      exact .here hs
    | opened =>
      simp only [hs, List.mem_filterMap] at h
      obtain ⟨q, hq, hf⟩ := h
      obtain ⟨p, hp, hst⟩ := Prog.search_sound prog hq
      obtain ⟨i, hd, hqs⟩ := Prog.found_eq.mp hf
      subst hd
      exact .back hs hp (hit_of_star hst hqs)
  · intro h
    unfold Prog.hits
    cases h with
    | here hs => simp [hs]
    | @back _ _ p _ ho hp hh =>
      simp only [ho, List.mem_filterMap]
      obtain ⟨q, i, hd, hq, hst⟩ := hh.entry rfl
      refine ⟨q, ?_, Prog.found_eq.mpr ⟨i, hd, hq⟩⟩
      refine Prog.search_complete prog (fun x hx => hl c x hx) ?_ hp hst
      intro x y hy
      exact hl x y (Prog.mem_openPreds.mp hy).2

/-! ## What the walk passes -/

theorem scan_succ (ops : List Op) (i : Nat) :
    scan ops (i + 1) =
      match ops.getD i .plain with
      | .store _ => .store i
      | .alloc => .alloc
      | o => if o.stops then .stop else scan ops i := rfl

theorem scan_succ_store {ops : List Op} {i : Nat} {z : Bool} (h : ops.getD i .plain = .store z) :
    scan ops (i + 1) = .store i := by
  rw [scan_succ, h]

/-- The walk passes an instruction that is clean. -/
theorem scan_succ_clean {ops : List Op} {i : Nat} (h : (ops.getD i .plain).clean = true) :
    scan ops (i + 1) = scan ops i := by
  rw [scan_succ]
  cases ho : ops.getD i .plain <;> simp_all [Op.clean, Op.stops]

theorem scan_opened : ∀ {ops : List Op} {e : Nat}, scan ops e = .opened →
    ∀ k, k < e → (ops.getD k .plain).clean = true
  | ops, 0, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | ops, e + 1, h, k, hk => by
    have hx : (ops.getD e .plain).clean = true := by
      rw [scan_succ] at h
      cases ho : ops.getD e .plain <;> simp_all [Op.clean, Op.stops]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · have h' : scan ops e = .opened := by rwa [scan_succ_clean hx] at h
      exact scan_opened h' k hk
    · exact hx

theorem scan_store : ∀ {ops : List Op} {e i : Nat}, scan ops e = .store i →
    i < e ∧ (∃ z, ops.getD i .plain = .store z) ∧
      ∀ k, i < k → k < e → (ops.getD k .plain).clean = true
  | ops, 0, i, h => by simp [scan] at h
  | ops, e + 1, i, h => by
    cases ho : ops.getD e .plain with
    | store z =>
      rw [scan_succ_store ho] at h
      simp only [Scan.store.injEq] at h
      subst h
      exact ⟨Nat.lt_succ_self _, ⟨z, ho⟩, fun k hk hk' => absurd hk' (Nat.not_lt.mpr hk)⟩
    | alloc => rw [scan_succ, ho] at h; simp at h
    | call => rw [scan_succ, ho] at h; simp [Op.stops] at h
    | pass => rw [scan_succ, ho] at h; simp [Op.stops] at h
    | plain | hold | read =>
      have hx : (ops.getD e .plain).clean = true := by rw [ho]; rfl
      have h' : scan ops e = .store i := by rwa [scan_succ_clean hx] at h
      obtain ⟨h1, h2, h3⟩ := scan_store h'
      refine ⟨by omega, h2, fun k hk hk' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · exact h3 k hk hk'
      · exact hx

/-- A step of a run along a clean instruction keeps what the walk found. -/
theorem Hit.next {prog : Prog} {p p' : Slot} {d : Slot} (hn : Next prog p p')
    (hc : (prog.opAt p).clean = true) (h : Hit prog p.1 p.2 d) : Hit prog p'.1 p'.2 d := by
  cases hn with
  | inBlock hi =>
    simp only [Prog.opAt] at hc
    cases h with
    | here hs => exact .here (by rwa [scan_succ_clean hc])
    | back ho hp hh => exact .back (by rwa [scan_succ_clean hc]) hp hh
  | jump hp => exact .back (by simp [scan]) hp h

/-- The store is found going back from the instruction after it. -/
theorem Hit.store {prog : Prog} {p p' : Slot} {z : Bool} (hn : Next prog p p')
    (hop : prog.opAt p = .store z) : Hit prog p'.1 p'.2 p := by
  cases hn with
  | inBlock hi =>
    exact .here (scan_succ_store hop)
  | jump hp => simp [Prog.opAt_end] at hop

/-! ## The escape -/

/-- No instruction `j` to `m - 1` of block `b` allocates `r`. -/
def Prog.NoAlloc (prog : Prog) (b j m : Nat) : Prop :=
  ∀ k, j ≤ k → k < m → prog.opAt (b, k) ≠ .alloc

theorem Prog.noAlloc_iff (prog : Prog) {b j m : Nat} :
    prog.noAlloc b j m = true ↔ prog.NoAlloc b j m := by
  unfold Prog.noAlloc Prog.NoAlloc
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq]
  constructor
  · intro h k hj hk
    rcases h k hk with h | h
    · omega
    · exact h
  · intro h k hk
    by_cases hj : k < j
    · exact .inl hj
    · exact .inr (h k (by omega) hk)

theorem Prog.NoAlloc.empty (prog : Prog) (b j : Nat) : prog.NoAlloc b j j :=
  fun _ h1 h2 => absurd h2 (by omega)

theorem Prog.NoAlloc.snoc {prog : Prog} {b j m : Nat} (h : prog.NoAlloc b j m)
    (hm : prog.opAt (b, m) ≠ .alloc) : prog.NoAlloc b j (m + 1) := by
  intro k h1 h2
  by_cases hk : k = m
  · subst hk; exact hm
  · exact h k h1 (by omega)

theorem Prog.mem_clearSuccs {prog : Prog} {c d : Nat} :
    d ∈ prog.clearSuccs c ↔ prog.NoAlloc c 0 (prog.len c) ∧ d ∈ prog.succs c := by
  unfold Prog.clearSuccs
  rw [← Prog.noAlloc_iff]
  cases prog.noAlloc c 0 (prog.len c) <;> simp

/-- `escapeBefore`: some instruction that uses the address is earlier in the
block of slot `(b, i)`, or in a block that reaches it by one edge or more,
and no allocation of `r` is between the two. -/
def Prog.EscBefore (prog : Prog) (b i : Nat) : Prop :=
  ∃ e : Slot, (prog.opAt e).escapes = true ∧
    ((e.1 = b ∧ e.2 < i ∧ prog.NoAlloc b (e.2 + 1) i) ∨
     (prog.NoAlloc e.1 (e.2 + 1) (prog.len e.1) ∧ prog.NoAlloc b 0 i ∧
       ∃ d ∈ prog.succs e.1, Star prog.clearSuccs d b))

theorem Prog.escapeBefore_iff (prog : Prog) {b i : Nat} :
    prog.escapeBefore b i = true ↔ prog.EscBefore b i := by
  unfold Prog.escapeBefore Prog.EscBefore
  simp only [List.any_eq_true, Prog.mem_slotsWhere (p := Op.escapes) (by decide),
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem,
    Prog.noAlloc_iff]
  have hlt : ∀ x y, y ∈ prog.clearSuccs x → y < prog.n :=
    fun x y hy => Prog.succs_lt (Prog.mem_clearSuccs.mp hy).2
  constructor
  · rintro ⟨e, he, ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩⟩
    · exact ⟨e, he, .inl ⟨h1, h2, h3⟩⟩
    · obtain ⟨d, hd, hs⟩ := Prog.search_sound prog h3
      exact ⟨e, he, .inr ⟨h1, h2, d, hd, hs⟩⟩
  · rintro ⟨e, he, ⟨h1, h2, h3⟩ | ⟨h1, h2, d, hd, hs⟩⟩
    · exact ⟨e, he, .inl ⟨⟨h1, h2⟩, h3⟩⟩
    · refine ⟨e, he, .inr ⟨⟨h1, h2⟩, ?_⟩⟩
      exact Prog.search_complete prog (fun x hx => Prog.succs_lt hx) hlt hd hs

/-- An instruction that is not the allocation keeps the escape. -/
theorem EscBefore.next {prog : Prog} {p p' : Slot} (hn : Next prog p p')
    (ha : prog.opAt p ≠ .alloc) (h : prog.EscBefore p.1 p.2) : prog.EscBefore p'.1 p'.2 := by
  obtain ⟨e, he, h⟩ := h
  cases hn with
  | @inBlock b i hi =>
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨e, he, .inl ⟨h1, by omega, h3.snoc ha⟩⟩
    · exact ⟨e, he, .inr ⟨h1, h2.snoc ha, h3⟩⟩
  | @jump b c hp =>
    have hc : c ∈ prog.succs b := Prog.mem_succs.mpr hp
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, d, hd, hs⟩
    · have hb : e.1 = b := h1
      subst hb
      exact ⟨e, he, .inr ⟨h3, Prog.NoAlloc.empty prog c 0, c, hc, .refl c⟩⟩
    · exact ⟨e, he, .inr ⟨h1, Prog.NoAlloc.empty prog c 0, d, hd,
        hs.tail (Prog.mem_clearSuccs.mpr ⟨h2, hc⟩)⟩⟩

theorem EscBefore.self {prog : Prog} {p p' : Slot} (hn : Next prog p p')
    (he : (prog.opAt p).escapes = true) : prog.EscBefore p'.1 p'.2 := by
  cases hn with
  | inBlock hi => exact ⟨_, he, .inl ⟨rfl, Nat.lt_succ_self _, Prog.NoAlloc.empty prog _ _⟩⟩
  | jump hp => simp [Prog.opAt_end, Op.escapes] at he

end Molint.ResultZeroEscape
