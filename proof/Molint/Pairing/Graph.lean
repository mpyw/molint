import Molint.Pairing.Run

/-!
# The graph: what `Prog.wf` gives, and how to build runs

Lemmas about reachability and about the lists of visits that make a run.
The soundness proof in `Sound.lean` builds a run from the chain of edges the
rule took, and these are its pieces.
-/

namespace Molint.Pairing

/-- A search finds only blocks that can be reached. -/
theorem Prog.reachFrom_reach (prog : Prog) (a : Nat) :
    ∀ (f x : Nat), x ∈ prog.reachFrom a f → prog.Reach a x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [Prog.reachFrom, List.mem_singleton] at hx
    subst hx
    exact .refl _
  | succ f ih =>
    intro x hx
    simp only [Prog.reachFrom, Prog.grow, List.mem_append, List.mem_filter] at hx
    rcases hx with hx | ⟨_, hx⟩
    · exact ih x hx
    · simp only [Bool.and_eq_true, List.any_eq_true, List.contains_iff_mem] at hx
      obtain ⟨_, e, he, hpred⟩ := hx
      exact .tail (ih _ hpred) ⟨e, he, rfl⟩

theorem placedP_reach {prog : Prog} {q z : Nat}
    (h : (PRef.phi z).placed prog q = true) : prog.hasU z = true ∧ prog.Reach z q := by
  simp only [PRef.placed, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1, prog.reachFrom_reach z prog.n q h.2⟩

theorem placedS_reach {prog : Prog} {q z : Nat}
    (h : (SRef.phi z).placed prog q = true) : prog.hasS z = true ∧ prog.Reach z q := by
  simp only [SRef.placed, Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1, prog.reachFrom_reach z prog.n q h.2⟩

/-- What `Prog.wf` says, one fact at a time. -/
structure Prog.WfFacts (prog : Prog) : Prop where
  pos : 0 < prog.n
  retLt : prog.ret < prog.n
  entryEdges : (prog.edges 0).isEmpty = true
  entryU : prog.hasU 0 = false
  entryS : prog.hasS 0 = false
  reach : ∀ b, b < prog.n → b ∈ prog.reachFrom 0 prog.n
  blocks : ∀ blk ∈ prog.blocks, blk.wf prog = true
  retP : prog.retP.placed prog prog.ret = true
  retDead : prog.retP.deadFree prog.retCheck = true
  retS : prog.retS.placed prog prog.ret = true
  retCoh : prog.retP.coh prog.retS = true

theorem Prog.wf_facts (prog : Prog) (h : prog.wf = true) : prog.WfFacts := by
  simp only [Prog.wf, Bool.and_eq_true, and_assoc, decide_eq_true_eq, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨h1, h2, h3, h4, h5, fun b hb => by simpa using h6 b hb, h7, h8, h9, h10, h11⟩

/-- Every block can be reached from the entry. -/
theorem Prog.wf_reach (prog : Prog) (h : prog.wf = true) :
    ∀ b, b < prog.n → prog.Reach 0 b :=
  fun b hb => prog.reachFrom_reach 0 prog.n b ((prog.wf_facts h).reach b hb)

/-- What the check gives for one edge of one block. -/
theorem Prog.wf_edge (prog : Prog) (h : prog.wf = true) {b : Nat} {e : Edge}
    (he : e ∈ prog.edges b) :
    e.pred < prog.n
    ∧ (prog.hasU b = true → e.uop.placed prog e.pred = true ∧ e.uop.deadFree e.ucheck = true)
    ∧ (prog.hasS b = true → e.sop.placed prog e.pred = true)
    ∧ (prog.hasU b = true → prog.hasS b = true → e.uop.coh e.sop = true) := by
  simp only [Prog.edges] at he
  split at he
  · rename_i blk hblk
    have hmem : blk ∈ prog.blocks := List.mem_of_getElem? hblk
    have hb := (prog.wf_facts h).blocks blk hmem
    simp only [Block.wf, List.all_eq_true] at hb
    have := hb e he
    have hU : prog.hasU b = blk.hasU := by simp [Prog.hasU, hblk]
    have hS : prog.hasS b = blk.hasS := by simp [Prog.hasS, hblk]
    rw [hU, hS]
    cases hu : blk.hasU <;> cases hs : blk.hasS <;>
      simp_all [Bool.and_eq_true, decide_eq_true_eq]
  · simp at he

/-- An edge of block `c` from `b` is the `k`-th one, for some `k`. -/
theorem Prog.step_index {prog : Prog} {b c : Nat} (h : prog.Step b c) :
    ∃ k : Nat, ∃ e : Edge, (prog.edges c)[k]? = some e ∧ e.pred = b := by
  unfold Prog.Step at h
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  exact ⟨k, e, hk, hb⟩

/-- Some run stands in any block that can be reached from the entry. -/
theorem Prog.valid_to {prog : Prog} {c : Nat} (h : prog.Reach 0 c) :
    ∃ path, Valid prog path ∧ here path = c := by
  induction h with
  | refl => exact ⟨[], .nil, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨path, hv, hh⟩ := ih
    obtain ⟨k, e, hk, hp⟩ := Prog.step_index hs
    exact ⟨⟨c, k⟩ :: path, .cons hv ⟨e, hk, hp.trans hh.symm⟩, rfl⟩

/-- A run that stands in `z` goes on to any block that `z` reaches, without
visiting `z` again. -/
theorem Prog.valid_extend {prog : Prog} {path : List Visit} {z : Nat}
    (hv : Valid prog path) (hz : here path = z) {c : Nat} (h : prog.Reach z c) :
    ∃ ext, Valid prog (ext ++ path) ∧ here (ext ++ path) = c ∧ ∀ w ∈ ext, w.blk ≠ z := by
  induction h with
  | refl => exact ⟨[], hv, hz, by simp⟩
  | @tail b c _ hs ih =>
    by_cases hc : c = z
    · exact ⟨[], hv, hz.trans hc.symm, by simp⟩
    · obtain ⟨ext, hv', hh, hne⟩ := ih
      obtain ⟨k, e, hk, hp⟩ := Prog.step_index hs
      refine ⟨⟨c, k⟩ :: ext, .cons hv' ⟨e, hk, hp.trans hh.symm⟩, rfl, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hc
      · exact hne w hw

/-- Visits that avoid `z` leave the value of its φ-node as it was. -/
theorem evalP_append_avoid (prog : Prog) {z : Nat} :
    ∀ (ext rest : List Visit), (∀ w ∈ ext, w.blk ≠ z) →
      evalP prog (ext ++ rest) (.phi z) = evalP prog rest (.phi z)
  | [], _, _ => rfl
  | w :: ext, rest, h => by
    have hw : w.blk ≠ z := h w (by simp)
    have := evalP_append_avoid prog ext rest (fun x hx => h x (by simp [hx]))
    simpa [evalP, hw] using this

theorem evalS_append_avoid (prog : Prog) {z : Nat} :
    ∀ (ext rest : List Visit), (∀ w ∈ ext, w.blk ≠ z) →
      evalS prog (ext ++ rest) (.phi z) = evalS prog rest (.phi z)
  | [], _, _ => rfl
  | w :: ext, rest, h => by
    have hw : w.blk ≠ z := h w (by simp)
    have := evalS_append_avoid prog ext rest (fun x hx => h x (by simp [hx]))
    simpa [evalS, hw] using this

/-- A reference that is no φ-node reads the same in every run. -/
theorem evalP_const (prog : Prog) (path path' : List Visit) {r : PRef}
    (h : ∀ z, r ≠ .phi z) : evalP prog path r = evalP prog path' r := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => cases path <;> cases path' <;> simp [evalP]

theorem evalS_const (prog : Prog) (path path' : List Visit) {r : SRef}
    (h : ∀ z, r ≠ .phi z) : evalS prog path r = evalS prog path' r := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => cases path <;> cases path' <;> simp [evalS]

/-- The latest visit is to `z`, entered by its `k`-th edge. -/
theorem evalP_visit (prog : Prog) {z k : Nat} {e : Edge} (rest : List Visit)
    (he : (prog.edges z)[k]? = some e) :
    evalP prog (⟨z, k⟩ :: rest) (.phi z) = (evalP prog rest e.uop).bind e.ucheck.apply := by
  simp [evalP, he]

theorem evalS_visit (prog : Prog) {z k : Nat} {e : Edge} (rest : List Visit)
    (he : (prog.edges z)[k]? = some e) :
    evalS prog (⟨z, k⟩ :: rest) (.phi z) = evalS prog rest e.sop := by
  simp [evalS, he]

end Molint.Pairing
