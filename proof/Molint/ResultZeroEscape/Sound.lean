import Molint.ResultZeroEscape.Complete

/-!
# A report is a run that reads the stored zero

Soundness builds a run from what the rule found: a walk from the entry to an
instruction that uses the address, on to the store, and from the store along
the clean path the walk went back over, to the read. Then it runs it, for
every choice the holder can make.
-/

namespace Molint.ResultZeroEscape

/-! ## Building walks -/

/-- The slots `(b, j)` to `(b, j + m - 1)`. -/
def seg (b : Nat) : Nat → Nat → List Slot
  | _, 0 => []
  | j, m + 1 => (b, j) :: seg b (j + 1) m

theorem mem_seg {b : Nat} : ∀ {j m : Nat} {q : Slot}, q ∈ seg b j m → q.1 = b ∧ j ≤ q.2 ∧ q.2 < j + m
  | _, 0, _, h => by simp [seg] at h
  | j, m + 1, q, h => by
    simp only [seg, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨rfl, Nat.le_refl _, by omega⟩
    · obtain ⟨h1, h2, h3⟩ := mem_seg h
      exact ⟨h1, by omega, by omega⟩

theorem along_seg {prog : Prog} {b : Nat} :
    ∀ {j m : Nat}, j + m ≤ prog.len b → Along prog (b, j) (seg b j m) (b, j + m)
  | j, 0, _ => .nil
  | j, m + 1, h => by
    have hj : j < prog.len b := by omega
    have := along_seg (prog := prog) (b := b) (j := j + 1) (m := m) (by omega)
    have e : j + 1 + m = j + (m + 1) := by omega
    rw [e] at this
    exact .cons (.inBlock hj) this

theorem along_append {prog : Prog} {p q r : Slot} {ps qs : List Slot}
    (h : Along prog p ps q) (h' : Along prog q qs r) : Along prog p (ps ++ qs) r := by
  induction h with
  | nil => exact h'
  | cons hn _ ih => exact .cons hn (ih h')

/-- A block runs to its end, and on to a block that it jumps to. -/
theorem along_block {prog : Prog} {b c : Nat} (h : b ∈ prog.preds c) :
    Along prog (b, 0) (seg b 0 (prog.len b) ++ [(b, prog.len b)]) (c, 0) := by
  have h1 := along_seg (prog := prog) (b := b) (j := 0) (m := prog.len b) (by omega)
  rw [Nat.zero_add] at h1
  exact along_append h1 (.cons (.jump h) .nil)

theorem along_star {prog : Prog} {x c : Nat} (h : Star prog.succs x c) :
    ∃ ps, Along prog (x, 0) ps (c, 0) := by
  induction h with
  | refl => exact ⟨[], .nil⟩
  | @head x y z hy _ ih =>
    obtain ⟨ps, hps⟩ := ih
    exact ⟨_, along_append (along_block (Prog.mem_succs.mp hy)) hps⟩

theorem seg_mem {b : Nat} : ∀ {j m k : Nat}, j ≤ k → k < j + m → (b, k) ∈ seg b j m
  | j, 0, k, _, h2 => absurd h2 (by omega)
  | j, m + 1, k, h1, h2 => by
    simp only [seg, List.mem_cons]
    by_cases hk : k = j
    · exact .inl (by rw [hk])
    · exact .inr (seg_mem (by omega) (by omega))

/-- A walk from the entry to a slot after an instruction that uses the
address, which it passes. -/
theorem esc_path {prog : Prog} (hf : prog.WfFacts) {b i : Nat} (hi : i ≤ prog.len b)
    (h : prog.EscBefore b i) :
    ∃ ps, Along prog (0, 0) ps (b, i) ∧ ∃ q ∈ ps, (prog.opAt q).escapes = true := by
  obtain ⟨e, he, h⟩ := h
  have hne : prog.opAt e ≠ .plain := fun h => by simp [h, Op.escapes] at he
  obtain ⟨he2, he1⟩ := Prog.opAt_lt hne
  obtain ⟨ps0, hps0⟩ := along_star (hf.reach e.1 he1)
  have hlast : ∀ b', i ≤ prog.len b' → Along prog (b', 0) (seg b' 0 i) (b', i) := by
    intro b' hb'
    have := along_seg (prog := prog) (b := b') (j := 0) (m := i) (by omega)
    rwa [Nat.zero_add] at this
  rcases h with ⟨h1, h2⟩ | ⟨d, hd, hs⟩
  · have hb : e.1 = b := h1
    subst hb
    refine ⟨ps0 ++ seg e.1 0 i, along_append hps0 (hlast e.1 hi), e, ?_, he⟩
    refine List.mem_append.mpr (.inr ?_)
    exact seg_mem (b := e.1) (j := 0) (m := i) (k := e.2) (Nat.zero_le _) (by omega)
  · obtain ⟨ps2, hps2⟩ := along_star hs
    have hblk := along_block (prog := prog) (Prog.mem_succs.mp hd)
    refine ⟨ps0 ++ ((seg e.1 0 (prog.len e.1) ++ [(e.1, prog.len e.1)]) ++ (ps2 ++ seg b 0 i)),
      along_append hps0 (along_append hblk (along_append hps2 (hlast b hi))), e, ?_, he⟩
    refine List.mem_append.mpr (.inr (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl ?_)))))
    exact seg_mem (b := e.1) (j := 0) (m := prog.len e.1) (k := e.2) (Nat.zero_le _) (by omega)

/-- The walk back from a slot, read forward: a walk from the store to the
slot, over instructions that are clean. -/
theorem hit_run {prog : Prog} :
    ∀ {c e : Nat} {d : Slot}, Hit prog c e d → e ≤ prog.len c →
      ∃ qs, Along prog d (d :: qs) (c, e) ∧ ∀ q ∈ qs, (prog.opAt q).clean = true := by
  intro c e d h
  induction h with
  | @here c e i hs =>
    intro he
    obtain ⟨hie, _, hcl⟩ := scan_store hs
    refine ⟨seg c (i + 1) (e - i - 1), ?_, ?_⟩
    · have h1 := along_seg (prog := prog) (b := c) (j := i + 1) (m := e - i - 1) (by omega)
      have e1 : i + 1 + (e - i - 1) = e := by omega
      rw [e1] at h1
      exact .cons (.inBlock (by omega)) h1
    · intro q hq
      obtain ⟨h1, h2, h3⟩ := mem_seg hq
      have : q = (c, q.2) := by rw [← h1]
      rw [this]
      exact hcl q.2 (by omega) (by omega)
  | @back c e p d ho hp _ ih =>
    intro he
    obtain ⟨qs, hq, hcl⟩ := ih (Nat.le_refl _)
    have h1 := along_seg (prog := prog) (b := c) (j := 0) (m := e) (by omega)
    rw [Nat.zero_add] at h1
    refine ⟨qs ++ [(p, prog.len p)] ++ seg c 0 e, ?_, ?_⟩
    · have := along_append (along_append hq (.cons (.jump hp) .nil)) h1
      simpa using this
    · intro q hq'
      simp only [List.mem_append, List.mem_singleton] at hq'
      rcases hq' with (hq' | rfl) | hq'
      · exact hcl q hq'
      · simp [Prog.opAt_end, Op.clean]
      · obtain ⟨h1, h2, h3⟩ := mem_seg hq'
        have : q = (c, q.2) := by rw [← h1]
        rw [this]
        exact scan_opened ho q.2 (by omega)

/-! ## Running them -/

/-- Whatever the holder does, a run goes on. -/
theorem runs_total (prog : Prog) : ∀ (ps : List Slot) (s : St), ∃ s', Runs prog ps s s'
  | [], s => ⟨s, .nil⟩
  | p :: ps, s => by
    have hx : ∃ s1, Exec p (prog.opAt p) s s1 := by
      generalize prog.opAt p = op
      cases op with
      | plain => exact ⟨s, .plain⟩
      | read => exact ⟨s, .read⟩
      | hold => exact ⟨_, .hold⟩
      | alloc => exact ⟨_, .alloc⟩
      | store z => exact ⟨_, .store z⟩
      | call => exact ⟨_, .callKeep⟩
      | pass => exact ⟨_, .passKeep⟩
    obtain ⟨s1, hs1⟩ := hx
    obtain ⟨s', hs'⟩ := runs_total prog ps s1
    exact ⟨s', .cons hs1 hs'⟩

theorem runs_split {prog : Prog} : ∀ {ps qs : List Slot} {s s'' : St},
    Runs prog (ps ++ qs) s s'' → ∃ s', Runs prog ps s s' ∧ Runs prog qs s' s''
  | [], _, s, _, h => ⟨s, .nil, h⟩
  | _ :: ps, qs, s, s'', h => by
    cases h with
    | cons hx hr =>
      obtain ⟨s', h1, h2⟩ := runs_split hr
      exact ⟨s', .cons hx h1, h2⟩

/-- Clean instructions leave what `r` holds, where it came from, and whether
anything has run since. -/
theorem runs_clean {prog : Prog} : ∀ {qs : List Slot} {s s' : St},
    Runs prog qs s s' → (∀ q ∈ qs, (prog.opAt q).clean = true) →
      s'.zero = s.zero ∧ s'.src = s.src ∧ s'.srcOut = s.srcOut ∧ s'.quiet = s.quiet ∧
        (s.out = true → s'.out = true)
  | _, s, _, .nil, _ => ⟨rfl, rfl, rfl, rfl, id⟩
  | _, s, _, @Runs.cons _ p ps _ s1 _ hx hr, hc => by
    have hp : (prog.opAt p).clean = true := hc p (List.mem_cons_self ..)
    have ih := runs_clean hr (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    have h1 : s1.zero = s.zero ∧ s1.src = s.src ∧ s1.srcOut = s.srcOut ∧ s1.quiet = s.quiet ∧
        (s.out = true → s1.out = true) := by
      generalize hop : prog.opAt p = op at hx hp
      cases hx <;> simp_all [Op.clean]
    obtain ⟨a1, a2, a3, a4, a5⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5⟩ := ih
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, fun h => b5 (a5 h)⟩

/-- Once the address is out, only the allocation takes it back. -/
theorem runs_out_keep {prog : Prog} : ∀ {ps : List Slot} {s s' : St},
    Runs prog ps s s' → (∀ q ∈ ps, prog.opAt q ≠ .alloc) → s.out = true → s'.out = true
  | _, s, _, .nil, _, h => h
  | _, s, _, @Runs.cons _ p ps _ s1 _ hx hr, hna, h => by
    have h1 : s1.out = true := by
      have hp : prog.opAt p ≠ .alloc := hna p (List.mem_cons_self ..)
      generalize hop : prog.opAt p = op at hx hp
      cases hx <;> simp_all
    exact runs_out_keep hr (fun q hq => hna q (List.mem_cons_of_mem _ hq)) h1

/-- A run that passes an instruction that uses the address, and then no
allocation, ends with the address out. -/
theorem runs_out {prog : Prog} : ∀ {ps : List Slot} {s s' : St},
    Runs prog ps s s' → (∀ q ∈ ps, prog.opAt q ≠ .alloc) →
      (∃ q ∈ ps, (prog.opAt q).escapes = true) → s'.out = true
  | _, s, _, .nil, _, ⟨q, hq, _⟩ => by simp at hq
  | _, s, _, @Runs.cons _ p ps _ s1 _ hx hr, hna, ⟨q, hq, he⟩ => by
    have hna' : ∀ q ∈ ps, prog.opAt q ≠ .alloc := fun q hq => hna q (List.mem_cons_of_mem _ hq)
    by_cases hp : (prog.opAt p).escapes = true
    · have h1 : s1.out = true := by
        generalize hop : prog.opAt p = op at hx hp
        cases hx <;> simp_all [Op.escapes]
      exact runs_out_keep hr hna' h1
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact absurd he hp
      · exact runs_out hr hna' ⟨q, hq, he⟩

end Molint.ResultZeroEscape
