import Molint.NilValue.Run

/-!
# The graph: what `Prog.wf` gives, and how to build runs

Lemmas about reachability and about the lists of visits that make a run.
The soundness proof in `Sound.lean` builds a run from the chain of φ edges
the rule took, and these are its pieces.
-/

namespace Molint.NilValue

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
      obtain ⟨_, p, hp, hpseen⟩ := hx
      exact .tail (ih _ hpseen) hp

theorem placed_reach {prog : Prog} {q z : Nat}
    (h : (Val.phi z).placed prog q = true) :
    ∃ ph, prog.phis[z]? = some ph ∧ prog.Reach ph.blk q := by
  simp only [Val.placed] at h
  cases hz : prog.phis[z]? with
  | none => simp [hz] at h
  | some ph =>
    simp only [hz, List.contains_iff_mem] at h
    exact ⟨ph, rfl, prog.reachFrom_reach ph.blk prog.n q h⟩

/-- What `Phi.wf` says of one operand. -/
theorem Phi.wf_op {prog : Prog} {bad : List Nat} {ph : Phi} (h : ph.wf prog bad = true)
    {k : Nat} {op : Operand} (hk : ph.ops[k]? = some op) :
    ∃ q, (prog.predsOf ph.blk)[k]? = some q ∧ op.val.placed prog q = true
      ∧ op.val.deadFree bad op.check = true := by
  simp only [Phi.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨_, _⟩, h3⟩ := h
  have hlt : k < ph.ops.length := (List.getElem?_eq_some_iff.mp hk).1
  have := h3 k hlt
  rw [hk] at this
  cases hq : (prog.predsOf ph.blk)[k]? with
  | none => simp [hq] at this
  | some q =>
    simp only [hq, Bool.and_eq_true] at this
    exact ⟨q, rfl, this.1, this.2⟩

/-- What `Prog.wf` says, one fact at a time. -/
structure Prog.WfFacts (prog : Prog) : Prop where
  pos : 0 < prog.n
  retLt : prog.ret < prog.n
  entryPreds : prog.predsOf 0 = []
  predsLt : ∀ b p, p ∈ prog.predsOf b → p < prog.n
  reach : ∀ b, b < prog.n → b ∈ prog.reachFrom 0 prog.n
  phis : ∀ ph ∈ prog.phis, ph.wf prog prog.badSet = true
  retPlaced : prog.retV.placed prog prog.ret = true
  retDead : prog.retV.deadFree prog.badSet prog.retCheck = true

theorem Prog.wf_facts (prog : Prog) (h : prog.wf = true) : prog.WfFacts := by
  simp only [Prog.wf, Bool.and_eq_true, and_assoc, decide_eq_true_eq, List.isEmpty_iff,
    List.all_eq_true, List.mem_range] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, ?_, fun b hb => by simpa using h5 b hb, h6, h7, h8⟩
  intro b p hp
  simp only [Prog.predsOf] at hp
  cases hb : prog.preds[b]? with
  | none => simp [hb] at hp
  | some ps =>
    simp only [hb, Option.getD_some] at hp
    have hmem : ps ∈ prog.preds := List.mem_of_getElem? hb
    simpa using h4 ps hmem p hp

/-- Every block can be reached from the entry. -/
theorem Prog.wf_reach (prog : Prog) (h : prog.wf = true) :
    ∀ b, b < prog.n → prog.Reach 0 b :=
  fun b hb => prog.reachFrom_reach 0 prog.n b ((prog.wf_facts h).reach b hb)

/-- An edge of block `c` from `b` is the `k`-th one, for some `k`. -/
theorem Prog.step_index {prog : Prog} {b c : Nat} (h : prog.Step b c) :
    ∃ k : Nat, (prog.predsOf c)[k]? = some b := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp h
  exact ⟨k, hk⟩

/-- Some run stands in any block that can be reached from the entry. -/
theorem Prog.valid_to {prog : Prog} {c : Nat} (h : prog.Reach 0 c) :
    ∃ path, Valid prog path ∧ here path = c := by
  induction h with
  | refl => exact ⟨[], .nil, rfl⟩
  | @tail b c _ hs ih =>
    obtain ⟨path, hv, hh⟩ := ih
    obtain ⟨k, hk⟩ := Prog.step_index hs
    exact ⟨⟨c, k⟩ :: path, .cons hv (by rw [hh]; exact hk), rfl⟩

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
      obtain ⟨k, hk⟩ := Prog.step_index hs
      have hv2 : Valid prog (⟨c, k⟩ :: (ext ++ path)) :=
        .cons hv' (by show (prog.predsOf c)[k]? = some (here (ext ++ path)); rw [hh]; exact hk)
      refine ⟨⟨c, k⟩ :: ext, hv2, rfl, ?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact hc
      · exact hne w hw

/-- Visits that avoid the block of a φ-node leave its value as it was. -/
theorem evalV_append_avoid (prog : Prog) {z : Nat} {ph : Phi} (hz : prog.phis[z]? = some ph) :
    ∀ (ext rest : List Visit), (∀ w ∈ ext, w.blk ≠ ph.blk) →
      evalV prog (ext ++ rest) (.phi z) = evalV prog rest (.phi z)
  | [], _, _ => rfl
  | w :: ext, rest, h => by
    have hw : w.blk ≠ ph.blk := h w (by simp)
    have := evalV_append_avoid prog hz ext rest (fun x hx => h x (by simp [hx]))
    simpa [evalV, hz, hw] using this

/-- A reference that is no φ-node reads the same in every run. -/
theorem evalV_const (prog : Prog) (path path' : List Visit) {r : Val}
    (h : ∀ z, r ≠ .phi z) : evalV prog path r = evalV prog path' r := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => cases path <;> cases path' <;> simp [evalV]

/-- The latest visit is to the block of the φ-node, entered by its `k`-th
edge. -/
theorem evalV_visit (prog : Prog) {z k : Nat} {ph : Phi} {op : Operand} (rest : List Visit)
    (hz : prog.phis[z]? = some ph) (hk : ph.ops[k]? = some op) :
    evalV prog (⟨ph.blk, k⟩ :: rest) (.phi z) = (evalV prog rest op.val).bind op.check.apply := by
  simp [evalV, hz, hk]

end Molint.NilValue
