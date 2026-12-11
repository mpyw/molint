import Molint.Memory.Walk

/-!
# The walks back from a load find every store a path with no store reads

`Prog.storesWalk` and `Prog.edgeWalk` (Rule.lean) are depth-first searches back from a load with
a set of the blocks entered, and a fuel of `prog.n + 1`. `Prog.Reads` (Walk.lean) is the path they
follow with no set and no fuel. This file proves the converse of `Prog.storesReaching_reads`: the
set prunes no path, and the fuel is enough.

The proof is for `edgeWalk`. A call leaves every block it entered *done* (`wk_Done`): its last store
is in the output, or, with none, the walk set `entry` there (the block is `blk`) or entered each of
its predecessors. A path then never leaves the blocks the walk entered. `storesWalk` is `edgeWalk`
with `blk := prog.n`, which no block is (`wk_storesWalk_eq`).
-/

namespace Molint.Memory

/-- As `Prog.Reads`, on a path that stops at `blk`: the walk of `pairStoresOnEdge` does not go on
from `blk`, where it records that a path brought nothing of its own. -/
inductive Prog.ReadsE (prog : Prog) (v : Var) (blk : Nat) : Pos → Nat → Nat → Prop where
  | here {b end_ i : Nat} : prog.lastStore v b end_ = some i → Prog.ReadsE prog v blk ⟨b, i⟩ b end_
  | step {d : Pos} {b end_ p : Nat} : prog.lastStore v b end_ = none → b ≠ blk → p ∈ prog.preds b →
      Prog.ReadsE prog v blk d p (prog.len p) → Prog.ReadsE prog v blk d b end_

/-- A path with no store from event `end_` of `b` back to `blk`. -/
inductive Prog.EntryE (prog : Prog) (v : Var) (blk : Nat) : Nat → Nat → Prop where
  | here {b end_ : Nat} : prog.lastStore v b end_ = none → b = blk → Prog.EntryE prog v blk b end_
  | step {b end_ p : Nat} : prog.lastStore v b end_ = none → b ≠ blk → p ∈ prog.preds b →
      Prog.EntryE prog v blk p (prog.len p) → Prog.EntryE prog v blk b end_

/-! ## One step of the loop over the predecessors -/

/-- One step of the loop over the predecessors in `Prog.edgeWalk`. -/
def wk_eStep (prog : Prog) (v : Var) (blk f : Nat) (acc : List Nat × List Pos × Bool) (p : Nat) :
    List Nat × List Pos × Bool :=
  if p ∈ acc.1 then acc else prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2

/-- One step of the loop over the predecessors in `Prog.storesWalk`. -/
def wk_sStep (prog : Prog) (v : Var) (f : Nat) (acc : List Nat × List Pos) (p : Nat) :
    List Nat × List Pos :=
  if p ∈ acc.1 then acc else prog.storesWalk v f p (prog.len p) (p :: acc.1) acc.2

theorem wk_edgeWalk_succ (prog : Prog) (v : Var) (blk f b end_ : Nat) (seen : List Nat)
    (out : List Pos) (entry : Bool) :
    prog.edgeWalk v blk (f + 1) b end_ seen out entry =
      match prog.lastStore v b end_ with
      | some i => (seen, out ++ [⟨b, i⟩], entry)
      | none =>
        if b = blk then (seen, out, true)
        else (prog.preds b).foldl (wk_eStep prog v blk f) (seen, out, entry) := rfl

theorem wk_storesWalk_succ (prog : Prog) (v : Var) (f b end_ : Nat) (seen : List Nat)
    (out : List Pos) :
    prog.storesWalk v (f + 1) b end_ seen out =
      match prog.lastStore v b end_ with
      | some i => (seen, out ++ [⟨b, i⟩])
      | none => (prog.preds b).foldl (wk_sStep prog v f) (seen, out) := rfl

/-! ## What a call of `edgeWalk` leaves behind -/

/-- Block `b`, read back from event `end_`, is done in a state of `edgeWalk`: its last store is
in `out`; with none, `entry` is set when `b` is `blk`, and every predecessor of `b` is in `seen`
when it is not. -/
def wk_Done (prog : Prog) (v : Var) (blk : Nat) (r : List Nat × List Pos × Bool) (b end_ : Nat) :
    Prop :=
  (∀ i, prog.lastStore v b end_ = some i → (⟨b, i⟩ : Pos) ∈ r.2.1) ∧
  (prog.lastStore v b end_ = none → b = blk → r.2.2 = true) ∧
  (prog.lastStore v b end_ = none → b ≠ blk → ∀ q ∈ prog.preds b, q ∈ r.1)

/-- From state `s` to state `r` of `edgeWalk`: the set and the output only grow, the set has no
repeats and holds blocks only, `entry` stays set, and every block entered on the way is done. -/
def wk_Grows (prog : Prog) (v : Var) (blk : Nat) (s r : List Nat × List Pos × Bool) : Prop :=
  s.1 ⊆ r.1 ∧ r.1.Nodup ∧ (∀ x ∈ r.1, x < prog.n) ∧ s.2.1 ⊆ r.2.1 ∧ (s.2.2 = true → r.2.2 = true) ∧
  ∀ p ∈ r.1, p ∉ s.1 → wk_Done prog v blk r p (prog.len p)

/-- A block that is done stays done as the walk goes on. -/
theorem wk_Done_mono {prog : Prog} {v : Var} {blk : Nat} {r t : List Nat × List Pos × Bool}
    {b end_ : Nat} (h : wk_Done prog v blk r b end_) (h1 : r.1 ⊆ t.1) (h2 : r.2.1 ⊆ t.2.1)
    (h3 : r.2.2 = true → t.2.2 = true) : wk_Done prog v blk t b end_ :=
  ⟨fun i hi => h2 (h.1 i hi), fun hn hb => h3 (h.2.1 hn hb), fun hn hb q hq => h1 (h.2.2 hn hb q hq)⟩

theorem wk_Grows_refl {prog : Prog} {v : Var} {blk : Nat} {s : List Nat × List Pos × Bool}
    (hnd : s.1.Nodup) (hlt : ∀ x ∈ s.1, x < prog.n) : wk_Grows prog v blk s s :=
  ⟨fun _ h => h, hnd, hlt, fun _ h => h, id, fun _ hp hn => absurd hp hn⟩

theorem wk_Grows_trans {prog : Prog} {v : Var} {blk : Nat} {s r t : List Nat × List Pos × Bool}
    (h : wk_Grows prog v blk s r) (h' : wk_Grows prog v blk r t) : wk_Grows prog v blk s t := by
  obtain ⟨a1, -, -, a4, a5, a6⟩ := h
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h'
  refine ⟨fun x hx => b1 (a1 hx), b2, b3, fun x hx => b4 (a4 hx), fun he => b5 (a5 he), ?_⟩
  intro p hp hn
  by_cases hr : p ∈ r.1
  · exact wk_Done_mono (a6 p hr hn) b1 b4 b5
  · exact b6 p hp hr

/-- What a call of `edgeWalk` with fuel `f` leaves behind, when the fuel and the blocks not yet
entered are more than the blocks: it grows the state, and its own block is done. -/
def wk_Spec (prog : Prog) (v : Var) (blk f : Nat) : Prop :=
  ∀ (b end_ : Nat) (seen : List Nat) (out : List Pos) (entry : Bool),
    seen.Nodup → (∀ x ∈ seen, x < prog.n) → prog.n + 1 ≤ f + seen.length →
    wk_Grows prog v blk (seen, out, entry) (prog.edgeWalk v blk f b end_ seen out entry) ∧
    wk_Done prog v blk (prog.edgeWalk v blk f b end_ seen out entry) b end_

/-- The loop over the predecessors grows the state, and enters each predecessor. -/
theorem wk_loop (prog : Prog) (v : Var) (blk f : Nat) (ih : wk_Spec prog v blk f) :
    ∀ (ps : List Nat) (acc : List Nat × List Pos × Bool),
      (∀ q ∈ ps, q < prog.n) → acc.1.Nodup → (∀ x ∈ acc.1, x < prog.n) →
      prog.n ≤ f + acc.1.length →
      wk_Grows prog v blk acc (ps.foldl (wk_eStep prog v blk f) acc) ∧
      ∀ q ∈ ps, q ∈ (ps.foldl (wk_eStep prog v blk f) acc).1
  | [], acc, _, hnd, hlt, _ => ⟨wk_Grows_refl hnd hlt, by simp⟩
  | p :: ps, acc, hps, hnd, hlt, hfuel => by
    simp only [List.foldl_cons]
    have hps' : ∀ q ∈ ps, q < prog.n := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    have hone : wk_Grows prog v blk acc (wk_eStep prog v blk f acc p) ∧
        p ∈ (wk_eStep prog v blk f acc p).1 := by
      by_cases hp : p ∈ acc.1
      · rw [show wk_eStep prog v blk f acc p = acc from ite_eq_left hp]
        exact ⟨wk_Grows_refl hnd hlt, hp⟩
      · rw [show wk_eStep prog v blk f acc p =
          prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2 from ite_eq_right hp]
        have hnd' : (p :: acc.1).Nodup := List.nodup_cons.mpr ⟨hp, hnd⟩
        have hlt' : ∀ x ∈ p :: acc.1, x < prog.n := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hps x (List.mem_cons_self ..)
          · exact hlt x hx
        obtain ⟨⟨c1, c2, c3, c4, c5, c6⟩, hdone⟩ :=
          ih p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2 hnd' hlt' (by simp only [List.length_cons]; omega)
        refine ⟨⟨fun x hx => c1 (List.mem_cons_of_mem _ hx), c2, c3, c4, c5, ?_⟩, c1 (List.mem_cons_self ..)⟩
        intro x hx hxn
        by_cases hxp : x = p
        · subst hxp
          exact hdone
        · exact c6 x hx (by simp [hxp, hxn])
    obtain ⟨hg, hpin⟩ := hone
    have hlen := List.Nodup.length_le_of_subset hnd hg.1
    obtain ⟨hg2, hq2⟩ := wk_loop prog v blk f ih ps _ hps' hg.2.1 hg.2.2.1 (by omega)
    refine ⟨wk_Grows_trans hg hg2, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hg2.1 hpin
    · exact hq2 q hq

/-- **A call of `edgeWalk` grows the state and leaves its own block done**, when the fuel and the
set together are more than the blocks. -/
theorem wk_spec (prog : Prog) (v : Var) (blk : Nat) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) :
    ∀ f, wk_Spec prog v blk f
  | 0 => by
    intro b end_ seen out entry hnd hlt hfuel
    have := List.Nodup.length_le_of_subset hnd (l₂ := List.range prog.n)
      (fun x hx => List.mem_range.mpr (hlt x hx))
    simp only [List.length_range] at this
    omega
  | f + 1 => by
    intro b end_ seen out entry hnd hlt hfuel
    rw [wk_edgeWalk_succ]
    cases hl : prog.lastStore v b end_ with
    | some i =>
      simp only
      have hn : prog.lastStore v b end_ ≠ none := by simp [hl]
      refine ⟨⟨fun _ h => h, hnd, hlt, fun _ h => List.mem_append_left _ h, id,
        fun _ hp hn => absurd hp hn⟩, ?_, fun h => absurd h hn, fun h => absurd h hn⟩
      intro j hj
      rw [hl] at hj
      cases hj
      exact List.mem_append_right _ (List.mem_singleton_self _)
    | none =>
      simp only
      have hs : ∀ j, prog.lastStore v b end_ ≠ some j := by simp [hl]
      by_cases hb : b = blk
      · rw [ite_eq_left hb]
        exact ⟨⟨fun _ h => h, hnd, hlt, fun _ h => h, fun _ => rfl, fun _ hp hn => absurd hp hn⟩,
          fun j h => absurd h (hs j), fun _ _ => rfl, fun _ h => absurd hb h⟩
      · rw [ite_eq_right hb]
        obtain ⟨hg, hq⟩ := wk_loop prog v blk f (wk_spec prog v blk hpred f) (prog.preds b)
          (seen, out, entry) (hpred b) hnd hlt (by simp only; omega)
        exact ⟨hg, fun j h => absurd h (hs j), fun _ h => absurd h hb, fun _ _ => hq⟩

/-- A path that reads `d` from a block that is done, in a state where every block of the set is
done, reads a store of the output. -/
theorem wk_readsE_out (prog : Prog) (v : Var) (blk : Nat) {r : List Nat × List Pos × Bool}
    (hc : ∀ p ∈ r.1, wk_Done prog v blk r p (prog.len p)) :
    ∀ {d : Pos} {b end_ : Nat}, prog.ReadsE v blk d b end_ → wk_Done prog v blk r b end_ → d ∈ r.2.1 := by
  intro d b end_ h
  induction h with
  | here hl => exact fun hd => hd.1 _ hl
  | step hl hne hp _ ih => exact fun hd => ih (hc _ (hd.2.2 hl hne _ hp))

/-- A path with no store from a block that is done, in a state where every block of the set is
done, reaches `blk` only if `entry` is set. -/
theorem wk_entryE_set (prog : Prog) (v : Var) (blk : Nat) {r : List Nat × List Pos × Bool}
    (hc : ∀ p ∈ r.1, wk_Done prog v blk r p (prog.len p)) :
    ∀ {b end_ : Nat}, prog.EntryE v blk b end_ → wk_Done prog v blk r b end_ → r.2.2 = true := by
  intro b end_ h
  induction h with
  | here hl heq => exact fun hd => hd.2.1 hl heq
  | step hl hne hp _ ih => exact fun hd => ih (hc _ (hd.2.2 hl hne _ hp))

/-- **`edgeWalk` from the load finds what every path reads, and sets `entry` when a path reaches
`blk` with no store.** -/
theorem wk_edgeWalk_complete (prog : Prog) (v : Var) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    (blk b end_ : Nat) :
    (∀ d, prog.ReadsE v blk d b end_ → d ∈ (prog.edgeWalk v blk (prog.n + 1) b end_ [] [] false).2.1) ∧
    (prog.EntryE v blk b end_ → (prog.edgeWalk v blk (prog.n + 1) b end_ [] [] false).2.2 = true) := by
  obtain ⟨⟨-, -, -, -, -, h6⟩, hdone⟩ :=
    wk_spec prog v blk hpred (prog.n + 1) b end_ [] [] false List.nodup_nil (by simp) (by simp)
  have hc := fun p hp => h6 p hp (List.not_mem_nil (a := p))
  exact ⟨fun d h => wk_readsE_out prog v blk hc h hdone, fun h => wk_entryE_set prog v blk hc h hdone⟩

/-! ## `storesWalk` is `edgeWalk` that never stops -/

/-- From a block, `storesWalk` is `edgeWalk` with `blk := prog.n`: no block is `prog.n`. -/
theorem wk_storesWalk_eq (prog : Prog) (v : Var) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) :
    ∀ (f b end_ : Nat) (seen : List Nat) (out : List Pos) (entry : Bool), b < prog.n →
      prog.storesWalk v f b end_ seen out =
        ((prog.edgeWalk v prog.n f b end_ seen out entry).1,
          (prog.edgeWalk v prog.n f b end_ seen out entry).2.1) := by
  intro f
  induction f with
  | zero => intro b end_ seen out entry _; rfl
  | succ f ih =>
    intro b end_ seen out entry hb
    rw [wk_storesWalk_succ, wk_edgeWalk_succ]
    cases prog.lastStore v b end_ with
    | some i => rfl
    | none =>
      simp only [show b ≠ prog.n by omega, ite_false]
      have key : ∀ (ps : List Nat), (∀ q ∈ ps, q < prog.n) → ∀ (acc : List Nat × List Pos × Bool),
          ps.foldl (wk_sStep prog v f) (acc.1, acc.2.1) =
            ((ps.foldl (wk_eStep prog v prog.n f) acc).1, (ps.foldl (wk_eStep prog v prog.n f) acc).2.1) := by
        intro ps
        induction ps with
        | nil => intro _ acc; rfl
        | cons p ps ihp =>
          intro hps acc
          simp only [List.foldl_cons]
          have hstep : wk_sStep prog v f (acc.1, acc.2.1) p =
              ((wk_eStep prog v prog.n f acc p).1, (wk_eStep prog v prog.n f acc p).2.1) := by
            by_cases hp : p ∈ acc.1
            · simp [wk_sStep, wk_eStep, hp]
            · simp only [wk_sStep, wk_eStep, hp, ite_false]
              exact ih p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2 (hps p (List.mem_cons_self ..))
          rw [hstep]
          exact ihp (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _
      exact key _ (hpred b) (seen, out, entry)

/-- A path from a block reads the same store when it stops at `prog.n`: it never meets it. -/
theorem wk_readsE_of_reads (prog : Prog) (v : Var) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) :
    ∀ {d : Pos} {b end_ : Nat}, prog.Reads v d b end_ → b < prog.n → prog.ReadsE v prog.n d b end_ := by
  intro d b end_ h
  induction h with
  | here hl => exact fun _ => .here hl
  | @step d b end_ p hl hp _ ih => exact fun hb => .step hl (by omega) hp (ih (hpred b p hp))

/-! ## The three statements -/

/-- **The walk of `storesReaching` finds every store a path with no store reads.** -/
theorem Prog.storesBefore_complete (prog : Prog) (v : Var)
    (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) {d : Pos} {b end_ : Nat} (hb : b < prog.n)
    (h : prog.Reads v d b end_) : d ∈ prog.storesBefore v b end_ := by
  unfold Prog.storesBefore
  rw [wk_storesWalk_eq prog v hpred (prog.n + 1) b end_ [] [] false hb]
  exact (wk_edgeWalk_complete prog v hpred prog.n b end_).1 d (wk_readsE_of_reads prog v hpred h hb)

/-- **The walk of `pairStoresOnEdge` finds every store a path with no store reads on the way to
`blk`, and sets `entry` when a path reaches `blk` with none.** Then `storesOnEdge` lists the
store the path reads, or the stores that reach the end of the `k`-th predecessor of `blk`. -/
theorem Prog.storesOnEdge_complete_reads (prog : Prog) (v : Var)
    (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) {d : Pos} {b i blk k : Nat} (hb : b < prog.n)
    (h : prog.ReadsE v blk d b i) : d ∈ prog.storesOnEdge v ⟨b, i⟩ blk k := by
  have hd := (wk_edgeWalk_complete prog v hpred blk b i).1 d h
  unfold Prog.storesOnEdge
  simp only
  split
  · split
    · exact List.mem_append_left _ hd
    · exact hd
  · exact hd

theorem Prog.storesOnEdge_complete_entry (prog : Prog) (v : Var)
    (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) {d : Pos} {b i blk k q : Nat} (hb : b < prog.n)
    (hq : (prog.preds blk)[k]? = some q) (h : prog.EntryE v blk b i)
    (hd : prog.Reads v d q (prog.len q)) : d ∈ prog.storesOnEdge v ⟨b, i⟩ blk k := by
  have hqn : q < prog.n := hpred blk q (List.mem_iff_getElem?.mpr ⟨k, hq⟩)
  have he := (wk_edgeWalk_complete prog v hpred blk b i).2 h
  unfold Prog.storesOnEdge
  simp only [he, ite_true, hq]
  exact List.mem_append_right _ (Prog.storesBefore_complete prog v hpred hqn hd)

end Molint.Memory
