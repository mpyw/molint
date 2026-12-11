import Molint.Memory.Sat

/-!
# The pieces of the soundness proof that need no walk

What settling a check does to a pair, what an extension of a run leaves
of the values a pair reads, and what a pair that no φ-node is in needs of
a run.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Settling a check -/

theorem isNil_idem (v : PV) :
    (Check.isNil.apply v).bind Check.isNil.apply = Check.isNil.apply v := by
  cases v <;> simp [Check.apply]

/-- The three ways a settled pair, that the check did not stop, comes about. -/
theorem settle_cases {a a' : Alt} (h : a.settle = (a', false)) :
    (a.check = .absent ∧ a' = a) ∨
    (a.check = .isNil ∧ (∃ z, a.ref = .phi z) ∧
      a' = { ref := a.ref, check := .absent, flag := true }) ∨
    (a.check = .isNil ∧ (∀ z, a.ref ≠ .phi z) ∧
      a' = { ref := .nilC, check := .absent, flag := a.flag }) := by
  obtain ⟨ref, check, flag⟩ := a
  cases check <;> cases ref <;> simp [Alt.settle] at h ⊢ <;> subst h <;> simp

theorem settle_absent {a a' : Alt} (h : a.settle = (a', false)) : a'.check = .absent := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp_all

theorem settle_ref {a a' : Alt} (h : a.settle = (a', false)) :
    a'.ref = a.ref ∨ (a'.ref = .nilC ∧ ∀ z, a.ref ≠ .phi z) := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨hc, hz, rfl⟩
  · simp
  · simp
  · exact .inr ⟨rfl, hz⟩

/-- Settling a check keeps a report: what the settled pair reports, the pair
as it was read reports, so long as the check can pass. -/
theorem settle_reported {prog : Prog} {T : List TEv} {a a' : Alt}
    (h : a.settle = (a', false)) (hd : a.ref.deadFree a.check = true)
    (hr : Alt.Reported prog T a') : Alt.Reported prog T a := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨hc, ⟨z, hz⟩, rfl⟩ | ⟨hc, hnp, rfl⟩
  · exact hr
  · obtain ⟨v, hv, hrep⟩ := hr
    refine ⟨v, ?_, hrep⟩
    unfold Prog.evalAlt at hv ⊢
    simp only [hz, hc, bind_absent] at hv ⊢
    cases ho : prog.evalP T (.phi z) with
    | none => simp [ho] at hv
    | some w =>
      simp only [ho, Option.bind_some] at hv ⊢
      cases hf : a.flag
      · simpa [hf] using hv
      · simpa [hf, isNil_idem] using hv
  · rcases hr' : a.ref with _ | _ | _ | z | ⟨b, i⟩
    · refine ⟨.nilC, ?_, rfl⟩
      cases hf : a.flag <;> simp [Prog.evalAlt, hr', hc, Prog.evalP, Check.apply, hf]
    · simp [hr', hc, PRef.deadFree] at hd
    · refine ⟨.nilChecked, ?_, rfl⟩
      cases hf : a.flag <;> simp [Prog.evalAlt, hr', hc, Prog.evalP, Check.apply, hf]
    · exact absurd hr' (hnp z)
    · simp [hr', hc, PRef.deadFree] at hd


/-! ## What an extension of a run leaves as it was -/

/-- Visits that leave out two blocks add to the trace no `enter` of the first and no load of the second. -/
theorem Prog.trace_append_avoid2 (prog : Prog) {z b : Nat} :
    ∀ (ext rest : List Visit), (∀ w ∈ ext, w.blk ≠ z) → (∀ w ∈ ext, w.blk ≠ b) →
      ∃ X, prog.trace (ext ++ rest) = X ++ prog.trace rest ∧
        (∀ t ∈ X, ∀ k, t ≠ TEv.enter z k) ∧ (∀ t ∈ X, ∀ y, t ≠ TEv.loadU b y ∧ t ≠ TEv.loadS b y)
  | [], rest, _, _ => ⟨[], rfl, by simp, by simp⟩
  | w :: ext, rest, hz, hb => by
    obtain ⟨X, hX, hX1, hX2⟩ := Prog.trace_append_avoid2 prog ext rest
      (fun x hx => hz x (List.mem_cons_of_mem _ hx)) (fun x hx => hb x (List.mem_cons_of_mem _ hx))
    have hwz : w.blk ≠ z := hz w (List.mem_cons_self ..)
    have hwb : w.blk ≠ b := hb w (List.mem_cons_self ..)
    refine ⟨prog.blockTrace w.blk ++ TEv.enter w.blk w.k :: X, ?_, ?_, ?_⟩
    · simp [Prog.trace_cons, hX]
    · intro t ht k
      rcases List.mem_append.mp ht with ht | ht
      · exact fun h => prog.blockTrace_not_enter w.blk t ht z k h
      · rcases List.mem_cons.mp ht with rfl | ht
        · intro h
          simp only [TEv.enter.injEq] at h
          exact hwz h.1
        · exact hX1 t ht k
    · intro t ht y
      rcases List.mem_append.mp ht with ht | ht
      · unfold Prog.blockTrace at ht
        rw [List.mem_reverse, List.mem_mapIdx] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        constructor <;> intro hxy <;> cases hj' : (prog.events w.blk)[j] <;>
          simp [Event.toT, hj'] at hxy <;> exact hwb hxy.1
      · rcases List.mem_cons.mp ht with rfl | ht
        · simp
        · exact hX2 t ht y

theorem Prog.evalP_ext_phi (prog : Prog) {z : Nat} (ext rest : List Visit) (h : ∀ w ∈ ext, w.blk ≠ z) :
    prog.evalP (prog.trace (ext ++ rest)) (.phi z) = prog.evalP (prog.trace rest) (.phi z) := by
  obtain ⟨X, hX, hX1, -⟩ := prog.trace_append_avoid2 (z := z) (b := z) ext rest h h
  rw [hX]
  exact prog.evalP_phi_skip X _ hX1

theorem Prog.evalS_ext_phi (prog : Prog) {z : Nat} (ext rest : List Visit) (h : ∀ w ∈ ext, w.blk ≠ z) :
    prog.evalS (prog.trace (ext ++ rest)) (.phi z) = prog.evalS (prog.trace rest) (.phi z) := by
  obtain ⟨X, hX, hX1, -⟩ := prog.trace_append_avoid2 (z := z) (b := z) ext rest h h
  rw [hX]
  exact prog.evalS_phi_skip X _ hX1

theorem Prog.evalP_ext_load (prog : Prog) {b i : Nat} (ext rest : List Visit) (h : ∀ w ∈ ext, w.blk ≠ b) :
    prog.evalP (prog.trace (ext ++ rest)) (.load b i) = prog.evalP (prog.trace rest) (.load b i) := by
  obtain ⟨X, hX, -, hX2⟩ := prog.trace_append_avoid2 (z := b) (b := b) ext rest h h
  rw [hX]
  exact prog.evalP_load_skip b i X _ (fun t ht => (hX2 t ht i).1)

theorem Prog.evalS_ext_load (prog : Prog) {b i : Nat} (ext rest : List Visit) (h : ∀ w ∈ ext, w.blk ≠ b) :
    prog.evalS (prog.trace (ext ++ rest)) (.load b i) = prog.evalS (prog.trace rest) (.load b i) := by
  obtain ⟨X, hX, -, hX2⟩ := prog.trace_append_avoid2 (z := b) (b := b) ext rest h h
  rw [hX]
  exact prog.evalS_load_skip b i X _ (fun t ht => (hX2 t ht i).2)

/-- A φ-node read after a visit of its block is the operand of the edge, read before it. -/
theorem Prog.evalP_visit_phi (prog : Prog) {blk k : Nat} {e : Edge} (R : List Visit)
    (hek : (prog.edges blk)[k]? = some e) :
    prog.evalP (prog.trace (⟨blk, k⟩ :: R)) (.phi blk) =
      (prog.evalP (prog.trace R) e.uop).bind e.ucheck.apply := by
  rw [Prog.evalP_trace_phi]
  simp [hek]

theorem Prog.evalS_visit_phi (prog : Prog) {blk k : Nat} {e : Edge} (R : List Visit)
    (hek : (prog.edges blk)[k]? = some e) :
    prog.evalS (prog.trace (⟨blk, k⟩ :: R)) (.phi blk) = prog.evalS (prog.trace R) e.sop := by
  rw [Prog.evalS_trace_phi]
  simp [hek]

/-- A run that ends where an edge into `blk` comes from goes on through the edge to `c`,
and never visits `blk` again. -/
theorem Prog.extend_phi {prog : Prog} (hf : prog.WfFacts) {c blk k : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) (hdom : prog.Dom blk c) (hc : c < prog.n)
    {R : List Visit} (hv : Valid prog R) (hh : here R = e.pred) :
    ∃ ext, Valid prog (ext ++ ⟨blk, k⟩ :: R) ∧ here (ext ++ ⟨blk, k⟩ :: R) = c ∧
      ∀ w ∈ ext, w.blk ≠ blk := by
  have hv1 : Valid prog (⟨blk, k⟩ :: R) := .cons hv ⟨e, hek, hh.symm⟩
  obtain ⟨ns, hw⟩ := hf.reach c hc
  exact Prog.extend_avoid hdom hw hv1 rfl

/-- The same, and the run does not visit `G`, a dominator of `blk`, either. -/
theorem Prog.extend_phi2 {prog : Prog} (hf : prog.WfFacts) {c blk k G : Nat} {e : Edge}
    (hek : (prog.edges blk)[k]? = some e) (hGP : prog.Dom G blk) (hne : G ≠ blk)
    (hdom : prog.Dom blk c) (hc : c < prog.n)
    {R : List Visit} (hv : Valid prog R) (hh : here R = e.pred) :
    ∃ ext, Valid prog (ext ++ ⟨blk, k⟩ :: R) ∧ here (ext ++ ⟨blk, k⟩ :: R) = c ∧
      ∀ w ∈ ext, w.blk ≠ blk ∧ w.blk ≠ G := by
  have hv1 : Valid prog (⟨blk, k⟩ :: R) := .cons hv ⟨e, hek, hh.symm⟩
  obtain ⟨ns, hw⟩ := hf.reach c hc
  obtain ⟨ext, hv', hh', hne'⟩ := Prog.extend_avoid2 hGP hdom hne hw hv1 rfl
  exact ⟨ext, hv', hh', hne'⟩

end Molint.Memory
