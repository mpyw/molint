import Molint.Memory.Sat

/-!
# Paths with no store, and the runs that follow them

`Prog.edgeWalk` and `Prog.storesWalk` (Rule.lean) go back from a load to the
stores it reads. The soundness of a step of the rule that reads a load along an
edge needs more than `Prog.Reads` gives: the path from the store to the load,
so that a run that is already given can be made to follow it, and which blocks
the path avoids, so that a φ-node or an earlier load keeps its value.

`Prog.Free v ok S e0 b end_` is that path: from the source block `S`, whose
events before `e0` a run has done, to event `end_` of `b`, through blocks that
pass `ok` and that store nothing into `v`. `Prog.free_run` extends a run that
stands in `S` along it, and the first store of `v` that the run leaves behind
`end_` of `b` is the one it left behind `e0` of `S`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Runs and their traces -/

/-- The end of a valid run is a valid run. -/
theorem Prog.valid_suffix {prog : Prog} : ∀ (A : List Visit) {B : List Visit},
    Valid prog (A ++ B) → Valid prog B
  | [], _, h => h
  | _ :: A, _, .cons h _ => Prog.valid_suffix A h

/-- A block a run visits reaches the block the run stands in. -/
theorem Prog.valid_reach {prog : Prog} : ∀ {R : List Visit}, Valid prog R →
    ∀ x ∈ R, prog.Reach x.blk (here R)
  | [], _, x, hx => by simp at hx
  | w :: rest, .cons hv ⟨e, he, hp⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact .refl _
    · exact .tail (Prog.valid_reach hv x hx) ⟨e, List.mem_of_getElem? he, hp⟩

/-- A run never enters the entry block again. -/
theorem Prog.valid_ne_entry {prog : Prog} (h0 : prog.edges 0 = []) : ∀ {R : List Visit}, Valid prog R →
    ∀ x ∈ R, x.blk ≠ 0
  | [], _, x, hx => by simp at hx
  | w :: rest, .cons hv ⟨e, he, _⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · intro hz
      rw [hz, h0] at he
      simp at he
    · exact Prog.valid_ne_entry h0 hv x hx

/-- A block a run visits is a block of the graph. -/
theorem Prog.valid_lt {prog : Prog} : ∀ {R : List Visit}, Valid prog R → ∀ x ∈ R, x.blk < prog.n
  | [], _, x, hx => by simp at hx
  | w :: rest, .cons hv ⟨e, he, hp⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Prog.step_lt ⟨e, List.mem_of_getElem? he, hp⟩
    · exact Prog.valid_lt hv x hx

/-- The walk of a run that goes on from `R`. -/
theorem Prog.blocksOf_append (ext R : List Visit) :
    Prog.blocksOf (ext ++ R) = ext.map Visit.blk ++ Prog.blocksOf R := by
  simp [Prog.blocksOf]

/-- `t` is something one of the visits `ext` did: the `enter` of the visit or an
event of its block. -/
def Prog.InVisits (prog : Prog) (ext : List Visit) (t : TEv) : Prop :=
  ∃ x ∈ ext, t = TEv.enter x.blk x.k ∨
    ∃ (j : Nat) (ev : Event), (prog.events x.blk)[j]? = some ev ∧ t = ev.toT x.blk j

/-- The trace of a run that goes on from `rest` is the trace of `rest` with what the new
visits did before it. -/
theorem Prog.trace_append (prog : Prog) :
    ∀ (ext rest : List Visit), ∃ X, prog.trace (ext ++ rest) = X ++ prog.trace rest ∧
      ∀ t ∈ X, prog.InVisits ext t
  | [], rest => ⟨[], rfl, by simp⟩
  | w :: ext, rest => by
    obtain ⟨X, hX, hX'⟩ := Prog.trace_append prog ext rest
    refine ⟨prog.blockTrace w.blk ++ TEv.enter w.blk w.k :: X, ?_, ?_⟩
    · simp [Prog.trace_cons, hX]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · unfold Prog.blockTrace at ht
        rw [List.mem_reverse, List.mem_mapIdx] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        exact ⟨w, List.mem_cons_self .., .inr ⟨j, _, List.getElem?_eq_getElem hj, rfl⟩⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact ⟨w, List.mem_cons_self .., .inl rfl⟩
        · obtain ⟨x, hx, h⟩ := hX' t ht
          exact ⟨x, List.mem_cons_of_mem _ hx, h⟩

/-- Visits that avoid `z` leave no `enter` of `z` in the trace. -/
theorem Prog.trace_append_noEnter (prog : Prog) {z : Nat} (ext rest : List Visit)
    (h : ∀ x ∈ ext, x.blk ≠ z) :
    ∃ X, prog.trace (ext ++ rest) = X ++ prog.trace rest ∧ ∀ t ∈ X, ∀ k, t ≠ TEv.enter z k := by
  obtain ⟨X, hX, hX'⟩ := prog.trace_append ext rest
  refine ⟨X, hX, fun t ht k htk => ?_⟩
  obtain ⟨x, hx, h1 | ⟨j, ev, _, h1⟩⟩ := hX' t ht
  · rw [htk] at h1
    simp only [TEv.enter.injEq] at h1
    exact h x hx h1.1.symm
  · rw [htk] at h1
    cases ev <;> simp [Event.toT] at h1

/-! ## The first store in a trace -/

/-- A block whose events before `end_` store nothing into `v`. -/
theorem Prog.find_evBefore_none (prog : Prog) {v : Var} {b end_ : Nat}
    (h : prog.lastStore v b end_ = none) : (prog.evBefore b end_).find? (TEv.stores v) = none := by
  rw [prog.find_evBefore v b end_, h]
  rfl

/-- The first store a run leaves behind an event of its block, when the block stores
before it. -/
theorem Prog.find_tailOf_some (prog : Prog) {v : Var} {R : List Visit} {e0 j : Nat}
    (h : prog.lastStore v (here R) e0 = some j) :
    (prog.tailOf R e0).find? (TEv.stores v) =
      ((prog.events (here R))[j]?).map fun ev => ev.toT (here R) j := by
  have hf := prog.find_evBefore v (here R) e0
  rw [h] at hf
  obtain ⟨ev, hev⟩ := prog.lastStore_event v h
  cases R with
  | nil => simpa [Prog.tailOf, here] using hf
  | cons w rest =>
    simp only [here] at hf hev ⊢
    simp only [Prog.tailOf, List.find?_append, hf, hev, Option.bind_some, Option.map_some]
    rfl

/-- The first store a run leaves behind an event of its block, when the block does not
store before it. -/
theorem Prog.find_tailOf_none (prog : Prog) {v : Var} (w : Visit) (rest : List Visit) {e0 : Nat}
    (h : prog.lastStore v w.blk e0 = none) :
    (prog.tailOf (w :: rest) e0).find? (TEv.stores v) = (prog.trace rest).find? (TEv.stores v) := by
  simp [Prog.tailOf, List.find?_append, prog.find_evBefore_none h, TEv.stores]

/-! ## Paths with no store -/

/-- A path with no store of `v`, from the source block `S`, whose events before `e0` a run
has done, to event `end_` of `b`. Each block after the source passes `ok` and stores nothing
into `v` before the point the path leaves it. -/
inductive Prog.Free (prog : Prog) (v : Var) (ok : Nat → Prop) (S e0 : Nat) : Nat → Nat → Prop where
  | refl : Prog.Free prog v ok S e0 S e0
  | step {b end_ p : Nat} : prog.lastStore v b end_ = none → ok b → p ∈ prog.preds b →
      Prog.Free prog v ok S e0 p (prog.len p) → Prog.Free prog v ok S e0 b end_

/-- **A run follows a path with no store.** A run that stands in the source goes on to the
end of the path, through blocks that pass `ok`, and the first store of `v` it leaves behind
`end_` of `b` is the one it left behind `e0` of the source. -/
theorem Prog.free_run (prog : Prog) {v : Var} {ok : Nat → Prop} {S e0 : Nat} :
    ∀ {b end_ : Nat}, prog.Free v ok S e0 b end_ → ∀ {R0 : List Visit}, Valid prog R0 → here R0 = S →
      ∃ ext : List Visit, Valid prog (ext ++ R0) ∧ here (ext ++ R0) = b ∧ (∀ x ∈ ext, ok x.blk) ∧
        (prog.tailOf (ext ++ R0) end_).find? (TEv.stores v) =
          (prog.tailOf R0 e0).find? (TEv.stores v) := by
  intro b end_ h
  induction h with
  | refl => intro R0 hv hh; exact ⟨[], hv, hh, by simp, rfl⟩
  | @step b end_ p hl hok hp _ ih =>
    intro R0 hv hh
    obtain ⟨ext, hv', hh', hok', hf⟩ := ih hv hh
    obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    refine ⟨⟨b, k⟩ :: ext, .cons hv' ⟨e, hk, hep.trans hh'.symm⟩, rfl, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hok
      · exact hok' x hx
    · have hlen := Prog.tailOf_len prog (ext ++ R0)
      rw [hh'] at hlen
      rw [← hf, hlen]
      exact prog.find_tailOf_none ⟨b, k⟩ (ext ++ R0) hl

/-- A path with no store, from a source that a run reaches. -/
theorem Prog.free_reach {prog : Prog} {v : Var} {ok : Nat → Prop} {S e0 : Nat} :
    ∀ {b end_ : Nat}, prog.Free v ok S e0 b end_ → prog.Reach S b := by
  intro b end_ h
  induction h with
  | refl => exact .refl _
  | @step b end_ p _ _ hp _ ih =>
    obtain ⟨e, he, hep⟩ := List.mem_map.mp hp
    exact .tail ih ⟨e, he, hep⟩

/-- When `A` dominates the end of a path that avoids `A`, it dominates the path's source: a
walk to the source without `A`, then the path, would reach the end without `A`. -/
theorem Prog.free_dom {prog : Prog} {v : Var} {ok : Nat → Prop} {S e0 b end_ A : Nat}
    (h : prog.Free v ok S e0 b end_) (hok : ∀ x, ok x → x ≠ A) (hdom : prog.Dom A b) :
    prog.Dom A S := by
  intro ns hw
  refine Classical.byContradiction fun hA => ?_
  obtain ⟨R0, hv, hh, hb⟩ := Prog.walk_valid hw
  obtain ⟨ext, hv', hh', hok', -⟩ := prog.free_run h hv hh
  have hw' := Prog.valid_walk hv'
  rw [hh', Prog.blocksOf_append, hb] at hw'
  rcases List.mem_append.mp (hdom _ hw') with h1 | h1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h1
    exact hok _ (hok' x hx) rfl
  · exact hA h1

/-- A path from a source that does not reach `w` avoids `w`. -/
theorem Prog.free_avoid_unreach {prog : Prog} {v : Var} {ok : Nat → Prop} {S e0 w : Nat}
    (hw : ¬ prog.Reach S w) :
    ∀ {b end_ : Nat}, prog.Free v ok S e0 b end_ → prog.Free v (fun x => ok x ∧ x ≠ w) S e0 b end_ := by
  intro b end_ h
  induction h with
  | refl => exact .refl
  | @step b end_ p hl hok hp hfr ih =>
    refine .step hl ⟨hok, fun hb => hw ?_⟩ hp ih
    rw [← hb]
    exact Prog.free_reach (.step hl hok hp hfr)

/-- A path that leaves each block at its end avoids a source that stores before its end. -/
theorem Prog.free_avoid_src {prog : Prog} {v : Var} {ok : Nat → Prop} {S j : Nat}
    (hS : prog.lastStore v S (prog.len S) = some j) :
    ∀ {b end_ : Nat}, prog.Free v ok S (prog.len S) b end_ → end_ = prog.len b →
      prog.Free v (fun x => ok x ∧ x ≠ S) S (prog.len S) b end_ := by
  intro b end_ h
  induction h with
  | refl => intro _; exact .refl
  | @step b end_ p hl hok hp _ ih =>
    intro hend
    refine .step hl ⟨hok, fun hb => ?_⟩ hp (ih rfl)
    subst hb hend
    rw [hS] at hl
    simp at hl

/-- A path that leaves each block at its end either avoids `w`, or goes on from its latest
pass of `w`, which stores nothing, to its end without `w`. -/
theorem Prog.free_split {prog : Prog} {v : Var} {ok : Nat → Prop} {S e0 w : Nat} :
    ∀ {b end_ : Nat}, prog.Free v ok S e0 b end_ → end_ = prog.len b →
      prog.Free v (fun x => ok x ∧ x ≠ w) S e0 b end_ ∨
        (prog.lastStore v w (prog.len w) = none ∧
          prog.Free v (fun x => ok x ∧ x ≠ w) w (prog.len w) b end_) := by
  intro b end_ h
  induction h with
  | refl => intro _; exact .inl .refl
  | @step b end_ p hl hok hp _ ih =>
    intro hend
    subst hend
    by_cases hbw : b = w
    · subst hbw
      exact .inr ⟨hl, .refl⟩
    · rcases ih rfl with h1 | ⟨hw, h1⟩
      · exact .inl (.step hl ⟨hok, hbw⟩ hp h1)
      · exact .inr ⟨hw, .step hl ⟨hok, hbw⟩ hp h1⟩

/-- A store a walk finds is at the end of a path with no store. -/
theorem Prog.reads_free {prog : Prog} {v : Var} {d : Pos} :
    ∀ {b end_ : Nat}, prog.Reads v d b end_ →
      ∃ e0, prog.lastStore v d.blk e0 = some d.idx ∧ prog.Free v (fun _ => True) d.blk e0 b end_ ∧
        (e0 = prog.len d.blk ∨ (d.blk = b ∧ e0 = end_)) := by
  intro b end_ h
  induction h with
  | @here b end_ i hl => exact ⟨end_, hl, .refl, .inr ⟨rfl, rfl⟩⟩
  | @step d b end_ p hl hp _ ih =>
    obtain ⟨e0, hl0, hfr, he0⟩ := ih
    refine ⟨e0, hl0, .step hl trivial hp hfr, .inl ?_⟩
    rcases he0 with he0 | ⟨hd, he0⟩
    · exact he0
    · rw [he0, hd]

/-- A store a walk finds from the end of a block: the path leaves each block at its end. -/
theorem Prog.reads_free_len {prog : Prog} {v : Var} {d : Pos} {q : Nat}
    (h : prog.Reads v d q (prog.len q)) :
    prog.lastStore v d.blk (prog.len d.blk) = some d.idx ∧
      prog.Free v (fun _ => True) d.blk (prog.len d.blk) q (prog.len q) := by
  obtain ⟨e0, hl, hfr, he0⟩ := prog.reads_free h
  have : e0 = prog.len d.blk := by
    rcases he0 with he0 | ⟨hd, he0⟩
    · exact he0
    · rw [he0, hd]
  subst this
  exact ⟨hl, hfr⟩

/-! ## What the walk of a step finds -/

/-- What `Prog.edgeWalk` finds, from event `end_` of `b`: each store it adds is the last
store of its block before the point a path with no store that avoids `blk` leaves it, and when
it sets `entry`, such a path starts at `blk` itself, which stores nothing before it. -/
theorem Prog.edgeWalk_spec (prog : Prog) (v : Var) (blk : Nat) :
    ∀ (f b end_ : Nat) (seen : List Nat) (out : List Pos) (entry : Bool),
      (∀ d ∈ (prog.edgeWalk v blk f b end_ seen out entry).2.1, d ∈ out ∨
        ∃ e0, prog.lastStore v d.blk e0 = some d.idx ∧ prog.Free v (· ≠ blk) d.blk e0 b end_) ∧
      ((prog.edgeWalk v blk f b end_ seen out entry).2.2 = true → entry = true ∨
        ∃ e0, prog.lastStore v blk e0 = none ∧ prog.Free v (· ≠ blk) blk e0 b end_) := by
  intro f
  induction f with
  | zero => intro b end_ seen out entry; exact ⟨fun d hd => .inl hd, fun h => .inl h⟩
  | succ f ih =>
    intro b end_ seen out entry
    simp only [Prog.edgeWalk]
    cases hl : prog.lastStore v b end_ with
    | some i =>
      refine ⟨fun d hd => ?_, fun h => .inl h⟩
      rcases List.mem_append.mp hd with hd | hd
      · exact .inl hd
      · rw [List.mem_singleton] at hd
        subst hd
        exact .inr ⟨end_, hl, .refl⟩
    | none =>
      by_cases hb : b = blk
      · subst hb
        simp only [ite_true]
        exact ⟨fun d hd => .inl hd, fun _ => .inr ⟨end_, hl, .refl⟩⟩
      · simp only [hb, ite_false]
        have key : ∀ (ps : List Nat), (∀ p ∈ ps, p ∈ prog.preds b) →
            ∀ (acc : List Nat × List Pos × Bool),
            (∀ d ∈ (ps.foldl (fun (acc : List Nat × List Pos × Bool) p =>
                if p ∈ acc.1 then acc
                else prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2) acc).2.1,
              d ∈ acc.2.1 ∨
                ∃ e0, prog.lastStore v d.blk e0 = some d.idx ∧ prog.Free v (· ≠ blk) d.blk e0 b end_) ∧
            ((ps.foldl (fun (acc : List Nat × List Pos × Bool) p =>
                if p ∈ acc.1 then acc
                else prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2) acc).2.2 = true →
              acc.2.2 = true ∨
                ∃ e0, prog.lastStore v blk e0 = none ∧ prog.Free v (· ≠ blk) blk e0 b end_) := by
          intro ps
          induction ps with
          | nil => intro _ acc; exact ⟨fun d hd => .inl hd, fun h => .inl h⟩
          | cons p ps ihp =>
            intro hps acc
            have hp : p ∈ prog.preds b := hps p (List.mem_cons_self ..)
            obtain ⟨h1, h2⟩ := ihp (fun x hx => hps x (List.mem_cons_of_mem _ hx))
              (if p ∈ acc.1 then acc
                else prog.edgeWalk v blk f p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2)
            simp only [List.foldl_cons]
            by_cases hpa : p ∈ acc.1
            · simp only [hpa, ite_true] at h1 h2 ⊢
              exact ⟨h1, h2⟩
            · simp only [hpa, ite_false] at h1 h2 ⊢
              obtain ⟨g1, g2⟩ := ih p (prog.len p) (p :: acc.1) acc.2.1 acc.2.2
              refine ⟨fun d hd => ?_, fun h => ?_⟩
              · rcases h1 d hd with h | h
                · rcases g1 d h with h | ⟨e0, he0, hfr⟩
                  · exact .inl h
                  · exact .inr ⟨e0, he0, .step hl hb hp hfr⟩
                · exact .inr h
              · rcases h2 h with h | h
                · rcases g2 h with h | ⟨e0, he0, hfr⟩
                  · exact .inl h
                  · exact .inr ⟨e0, he0, .step hl hb hp hfr⟩
                · exact .inr h
        exact key _ (fun _ h => h) _

/-- **The stores of a step.** A store that `Prog.storesOnEdge` lists is found by the walk from
the load, at the source of a path with no store that avoids `blk`, or, when the walk reaches
`blk` with no store, the store reaches the end of `blk`'s `k`-th predecessor. -/
theorem Prog.storesOnEdge_spec (prog : Prog) {v : Var} {b i blk k : Nat} {d : Pos}
    (h : d ∈ prog.storesOnEdge v ⟨b, i⟩ blk k) :
    (∃ e0, prog.lastStore v d.blk e0 = some d.idx ∧ prog.Free v (· ≠ blk) d.blk e0 b i) ∨
      (∃ q, (prog.preds blk)[k]? = some q ∧ prog.Reads v d q (prog.len q) ∧
        ∃ e0, prog.lastStore v blk e0 = none ∧ prog.Free v (· ≠ blk) blk e0 b i) := by
  obtain ⟨h1, h2⟩ := prog.edgeWalk_spec v blk (prog.n + 1) b i [] [] false
  have hout : d ∈ (prog.edgeWalk v blk (prog.n + 1) b i [] [] false).2.1 →
      ∃ e0, prog.lastStore v d.blk e0 = some d.idx ∧ prog.Free v (· ≠ blk) d.blk e0 b i := by
    intro hd
    rcases h1 d hd with hd | hd
    · simp at hd
    · exact hd
  unfold Prog.storesOnEdge at h
  simp only at h
  split at h
  · rename_i hentry
    have he : ∃ e0, prog.lastStore v blk e0 = none ∧ prog.Free v (· ≠ blk) blk e0 b i := by
      rcases h2 hentry with h | h
      · simp at h
      · exact h
    split at h
    · rename_i q hq
      rcases List.mem_append.mp h with h | h
      · exact .inl (hout h)
      · refine .inr ⟨q, hq, ?_, he⟩
        unfold Prog.storesBefore at h
        rcases prog.storesWalk_reads v _ _ _ _ _ d h with h | h
        · simp at h
        · exact h
    · exact .inl (hout h)
  · exact .inl (hout h)

end Molint.Memory
