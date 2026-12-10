import Molint.ResultZeroEscape.Sound

/-!
# What is proved

These theorems replace the former spec `result_zero_escape`, written in FSL
and removed from the repository (readable at 2ab8960). Its three claims are
here as `reports_sound`, `reports_complete` (in `Complete.lean`) and
`no_report_when_interrupted`, and its three rejected rules are in
`Counter.lean`.

A run is a walk of the graph (`Along`) and the states that it can leave
(`Runs`). Code that runs may write `r` once the address is out, with either
value or none, so "every state" is "whatever the holder does".
-/

namespace Molint.ResultZeroEscape

theorem Next.ne_entry {prog : Prog} (hf : prog.WfFacts) {p p' : Slot}
    (hn : Next prog p p') : p' ≠ (0, 0) := by
  cases hn with
  | inBlock hi => simp
  | @jump b c hp =>
    intro h
    have hc : c = 0 := by simpa using (Prod.mk.inj h).1
    subst hc
    simp [hf.entry] at hp

theorem along_ne {prog : Prog} (hf : prog.WfFacts) :
    ∀ {ps : List Slot} {p q : Slot}, Along prog p ps q → p ≠ (0, 0) → ∀ x ∈ ps, x ≠ (0, 0)
  | _, _, _, .nil, _, x, hx => by simp at hx
  | _, p, _, .cons hn ha, hp, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hp
    · exact along_ne hf ha (Next.ne_entry hf hn) x hx

/-- A run from the entry that passes an instruction that uses the address
has the address out where it ends. The allocation is the first instruction
of the entry, and the only one. -/
theorem out_of_path {prog : Prog} (hf : prog.WfFacts) {ps : List Slot} {q : Slot} {s : St}
    (hps : Along prog (0, 0) ps q) (hesc : ∃ x ∈ ps, (prog.opAt x).escapes = true)
    (hr : Runs prog ps St.init s) : s.out = true := by
  cases hps with
  | nil => obtain ⟨x, hx, _⟩ := hesc; simp at hx
  | cons hn ha =>
    cases hr with
    | cons hx hr' =>
      have hne := along_ne hf ha (Next.ne_entry hf hn)
      refine runs_out hr' (fun x hx h => ?_) ?_
      · exact hne x hx (let ⟨h1, h2⟩ := hf.allocOnly x.1 x.2 h; Prod.ext h1 h2)
      · obtain ⟨x, hx, he⟩ := hesc
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [hf.alloc0, Op.escapes] at he
        · exact ⟨x, hx, he⟩

/-- **Soundness: a report means a run reads the zero that the store wrote,
after the address escaped, with no code run since, whatever the holder
does.** The run exists, and every state it can leave has `r` holding the
store's zero, the address out when the store ran, and no code since. -/
theorem Prog.reports_sound (prog : Prog) (hwf : prog.wf = true) {b i : Nat}
    (h : prog.reports b i = true) :
    ∃ rd ps, prog.opAt rd = .read ∧ Along prog (0, 0) ps rd ∧
      (∃ s, Runs prog ps St.init s) ∧ ∀ s, Runs prog ps St.init s → s.reads (b, i) := by
  have hf := prog.wf_facts hwf
  unfold Prog.reports at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hop, hrs⟩, hesc⟩ := h
  have hi : i < prog.len b := (Prog.opAt_lt (prog := prog) (s := (b, i)) (by simp [hop])).1
  unfold Prog.readStores at hrs
  rw [List.mem_flatMap] at hrs
  obtain ⟨rd, hrd, hhits⟩ := hrs
  have hrdop : prog.opAt rd = .read := Prog.mem_reads.mp hrd
  have hhit := (Prog.hits_iff prog hf.predsLt).mp hhits
  obtain ⟨qs, hqs, hcl⟩ := hit_run hhit (by
    have := (Prog.opAt_lt (prog := prog) (s := rd) (by simp [hrdop])).1
    omega)
  obtain ⟨ps1, hps1, hesc1⟩ :=
    esc_path hf (Nat.le_of_lt hi) ((Prog.escapeBefore_iff prog).mp hesc)
  refine ⟨rd, ps1 ++ (b, i) :: qs, hrdop, along_append hps1 hqs, runs_total prog _ _, ?_⟩
  intro s hs
  obtain ⟨s1, hs1, hs2⟩ := runs_split hs
  have hout : s1.out = true := out_of_path hf hps1 hesc1 hs1
  cases hs2 with
  | @cons _ _ _ s2 _ hx hr =>
    have hx' : Exec (b, i) (.store true) s1 s2 := by simpa [hop] using hx
    cases hx'
    obtain ⟨c1, c2, c3, c4, _⟩ := runs_clean hr hcl
    exact ⟨c1, c2, by rw [c3, hout], c4⟩

/-- **A report is exactly a run that reads the stored zero after the address
escaped, with no code in between.** -/
theorem Prog.reports_iff (prog : Prog) (hwf : prog.wf = true) {b i : Nat} :
    prog.reports b i = true ↔
      ∃ rd ps, prog.opAt rd = .read ∧ Along prog (0, 0) ps rd ∧
        ∃ s, Runs prog ps St.init s ∧ s.reads (b, i) := by
  constructor
  · intro h
    obtain ⟨rd, ps, hrd, hps, ⟨s, hs⟩, hall⟩ := prog.reports_sound hwf h
    exact ⟨rd, ps, hrd, hps, s, hs, hall s hs⟩
  · rintro ⟨rd, ps, hrd, hps, s, hs, hr⟩
    exact prog.reports_complete (prog.wf_facts hwf).predsLt hrd hps hs hr

/-- **Interruption means no report.** When every walk from the store to a
read passes an instruction that may run other code, or that writes `r`, the
store is not reported. -/
theorem Prog.no_report_when_interrupted (prog : Prog) (hwf : prog.wf = true) {b i : Nat}
    (h : ∀ rd qs, prog.opAt rd = .read → Along prog (b, i) ((b, i) :: qs) rd →
      ∃ q ∈ qs, (prog.opAt q).clean = false) :
    prog.reports b i = false := by
  refine Classical.byContradiction fun hr => ?_
  have hr : prog.reports b i = true := by simpa using hr
  have hf := prog.wf_facts hwf
  unfold Prog.reports at hr
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hr
  obtain ⟨⟨_, hrs⟩, _⟩ := hr
  unfold Prog.readStores at hrs
  rw [List.mem_flatMap] at hrs
  obtain ⟨rd, hrd, hhits⟩ := hrs
  have hrdop : prog.opAt rd = .read := Prog.mem_reads.mp hrd
  have hhit := (Prog.hits_iff prog hf.predsLt).mp hhits
  obtain ⟨qs, hqs, hcl⟩ := hit_run hhit (by
    have := (Prog.opAt_lt (prog := prog) (s := rd) (by simp [hrdop])).1
    omega)
  obtain ⟨q, hq, hq'⟩ := h rd qs hrdop hqs
  rw [hcl q hq] at hq'
  exact Bool.noConfusion hq'

/-- **Interruption means no report, as runs say it.** When no run reads the
store's zero without code in between, the store is not reported. -/
theorem Prog.no_report_when_no_clean_read (prog : Prog) (hwf : prog.wf = true) {b i : Nat}
    (h : ∀ rd ps s, prog.opAt rd = .read → Along prog (0, 0) ps rd →
      Runs prog ps St.init s → ¬ s.reads (b, i)) :
    prog.reports b i = false := by
  refine Classical.byContradiction fun hr => ?_
  have hr : prog.reports b i = true := by simpa using hr
  obtain ⟨rd, ps, hrd, hps, s, hs, hrs⟩ := (prog.reports_iff hwf).mp hr
  exact h rd ps s hrd hps hs hrs

/-- Without an instruction that uses the address, nothing is reported. -/
theorem Prog.silent_without_escape (prog : Prog) {b i : Nat}
    (h : ∀ q, (prog.opAt q).escapes = false) : prog.reports b i = false := by
  refine Classical.byContradiction fun hr => ?_
  have hr : prog.reports b i = true := by simpa using hr
  unfold Prog.reports at hr
  simp only [Bool.and_eq_true] at hr
  obtain ⟨e, he, _⟩ := (Prog.escapeBefore_iff prog).mp hr.2
  rw [h e] at he
  exact Bool.noConfusion he

/-- The other way round: a store that is not reported is not read, as its
zero, by any run that has the address out and no code in between. -/
theorem Prog.no_clean_read_of_silent (prog : Prog) (hwf : prog.wf = true) {b i : Nat}
    (h : prog.reports b i = false) :
    ∀ rd ps s, prog.opAt rd = .read → Along prog (0, 0) ps rd →
      Runs prog ps St.init s → ¬ s.reads (b, i) := by
  intro rd ps s hrd hps hs hr
  have := prog.reports_complete (prog.wf_facts hwf).predsLt hrd hps hs hr
  rw [h] at this
  exact Bool.noConfusion this

end Molint.ResultZeroEscape
