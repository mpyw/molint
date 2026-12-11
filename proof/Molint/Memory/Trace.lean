import Molint.Memory.Run

/-!
# What a trace says: lemmas about the values of a run

`Run.lean` defines the value of a φ-node, of a load, and of the variable
after a trace, each by recursion on the trace, the latest event first.
These lemmas say what an event that is not the one a value reads leaves as
it was. Each is used by a proof that builds a run, to read a value off a
trace it has put together.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- No check on a value reads it as it is. -/
theorem bind_absent (o : Option PV) : o.bind Check.absent.apply = o := by
  cases o <;> simp [Check.apply]

/-- A φ-node of the pointer reads past every event but the `enter` of its
own block. -/
theorem Prog.evalP_phi_skip (prog : Prog) {z : Nat} :
    ∀ (pre T : List TEv), (∀ e ∈ pre, ∀ k, e ≠ TEv.enter z k) →
      prog.evalP (pre ++ T) (.phi z) = prog.evalP T (.phi z)
  | [], _, _ => rfl
  | e :: pre, T, h => by
    have ih := Prog.evalP_phi_skip prog pre T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he := h e (List.mem_cons_self ..)
    cases e with
    | enter b k =>
      have : b ≠ z := fun hb => he k (by rw [hb])
      simpa [Prog.evalP, this] using ih
    | _ => simpa [Prog.evalP] using ih

theorem Prog.evalS_phi_skip (prog : Prog) {z : Nat} :
    ∀ (pre T : List TEv), (∀ e ∈ pre, ∀ k, e ≠ TEv.enter z k) →
      prog.evalS (pre ++ T) (.phi z) = prog.evalS T (.phi z)
  | [], _, _ => rfl
  | e :: pre, T, h => by
    have ih := Prog.evalS_phi_skip prog pre T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have he := h e (List.mem_cons_self ..)
    cases e with
    | enter b k =>
      have : b ≠ z := fun hb => he k (by rw [hb])
      simpa [Prog.evalS, this] using ih
    | _ => simpa [Prog.evalS] using ih

theorem Prog.trace_cons (prog : Prog) (v : Visit) (rest : List Visit) :
    prog.trace (v :: rest) = prog.blockTrace v.blk ++ TEv.enter v.blk v.k :: prog.trace rest := rfl

theorem Prog.trace_nil (prog : Prog) : prog.trace [] = prog.blockTrace 0 := rfl

/-- A block's own events are not an `enter`. -/
theorem Prog.blockTrace_not_enter (prog : Prog) (b : Nat) :
    ∀ e ∈ prog.blockTrace b, ∀ z k, e ≠ TEv.enter z k := by
  intro e he z k
  unfold Prog.blockTrace at he
  rw [List.mem_reverse, List.mem_mapIdx] at he
  obtain ⟨i, hi, rfl⟩ := he
  cases (prog.events b)[i] <;> simp [Event.toT]

/-- The value of a φ-node of the pointer after one more visit. -/
theorem Prog.evalP_trace_phi (prog : Prog) (v : Visit) (rest : List Visit) (z : Nat) :
    prog.evalP (prog.trace (v :: rest)) (.phi z) =
      if v.blk = z then
        match (prog.edges z)[v.k]? with
        | some e => (prog.evalP (prog.trace rest) e.uop).bind e.ucheck.apply
        | none => none
      else prog.evalP (prog.trace rest) (.phi z) := by
  rw [Prog.trace_cons, Prog.evalP_phi_skip prog _ _ (prog.blockTrace_not_enter v.blk |> fun h e he k => h e he z k)]
  by_cases h : v.blk = z <;> simp [Prog.evalP, h] <;> cases (prog.edges z)[v.k]? <;> rfl

theorem Prog.evalS_trace_phi (prog : Prog) (v : Visit) (rest : List Visit) (z : Nat) :
    prog.evalS (prog.trace (v :: rest)) (.phi z) =
      if v.blk = z then
        match (prog.edges z)[v.k]? with
        | some e => prog.evalS (prog.trace rest) e.sop
        | none => none
      else prog.evalS (prog.trace rest) (.phi z) := by
  rw [Prog.trace_cons, Prog.evalS_phi_skip prog _ _ (prog.blockTrace_not_enter v.blk |> fun h e he k => h e he z k)]
  by_cases h : v.blk = z <;> simp [Prog.evalS, h] <;> cases (prog.edges z)[v.k]? <;> rfl

end Molint.Memory
