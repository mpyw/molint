import Molint.ResultZeroEscape.Rule

/-!
# What the search finds

`Model.lean` searches the graph by rounds, and `Rule.lean` builds the walk
of `storesUntil` and the reach of `escapeBefore` on it. This file proves that
the search finds exactly the blocks that a path of edges reaches, and states
the walk and the escape as facts about paths, which `Theorems.lean` builds
runs from. The completeness half is what the proof of "an uninterrupted read
is reported" needs, and no part of it is assumed.
-/

namespace Molint.ResultZeroEscape

/-- `y` is reached from `x` by edges `step`. -/
inductive Star (step : Nat → List Nat) : Nat → Nat → Prop where
  | refl (x : Nat) : Star step x x
  | head {x y z : Nat} : y ∈ step x → Star step y z → Star step x z

theorem Star.trans {step : Nat → List Nat} {x y z : Nat}
    (h : Star step x y) (h' : Star step y z) : Star step x z := by
  induction h with
  | refl => exact h'
  | head hs _ ih => exact .head hs (ih h')

theorem Star.tail {step : Nat → List Nat} {x y z : Nat}
    (h : Star step x y) (hs : z ∈ step y) : Star step x z :=
  h.trans (.head hs (.refl z))

/-! ## The rounds -/

theorem mem_closeStep {n : Nat} {step : Nat → List Nat} {S : List Nat} {y : Nat} :
    y ∈ closeStep n step S ↔ y < n ∧ (y ∈ S ∨ ∃ x ∈ S, y ∈ step x) := by
  simp [closeStep, List.mem_filter, List.mem_range]

/-- A set that one more edge does not grow. -/
def Closed (n : Nat) (step : Nat → List Nat) (T : List Nat) : Prop :=
  ∀ x ∈ T, ∀ y ∈ step x, y < n → y ∈ T

theorem closeStep_nodup (n : Nat) (step : Nat → List Nat) (S : List Nat) :
    (closeStep n step S).Nodup :=
  List.Pairwise.filter _ List.nodup_range

theorem closeStep_lt {n : Nat} {step : Nat → List Nat} {S : List Nat} :
    ∀ y ∈ closeStep n step S, y < n := fun _ hy => (mem_closeStep.mp hy).1

theorem close_keeps {n : Nat} {step : Nat → List Nat} :
    ∀ (k : Nat) (S : List Nat) (y : Nat), y ∈ S → y < n → y ∈ close n step k S
  | 0, _, _, hy, _ => hy
  | k + 1, S, y, hy, hn =>
    close_keeps k (closeStep n step S) y (mem_closeStep.mpr ⟨hn, .inl hy⟩) hn

/-- What the rounds find is closed under the invariant `P`, when `S` is. -/
theorem close_inv {n : Nat} {step : Nat → List Nat} (P : Nat → Prop)
    (hstep : ∀ x, P x → ∀ y ∈ step x, P y) :
    ∀ (k : Nat) (S : List Nat), (∀ x ∈ S, P x) → ∀ y ∈ close n step k S, P y
  | 0, _, hS, y, hy => hS y hy
  | k + 1, S, hS, y, hy => by
    refine close_inv P hstep k (closeStep n step S) ?_ y hy
    intro z hz
    rcases (mem_closeStep.mp hz).2 with hz | ⟨x, hx, hz⟩
    · exact hS z hz
    · exact hstep x (hS x hx) z hz

theorem closeStep_closed {n : Nat} {step : Nat → List Nat} {S : List Nat}
    (hc : Closed n step S) : Closed n step (closeStep n step S) := by
  have hsub : ∀ z ∈ closeStep n step S, z ∈ S := by
    intro z hz
    rcases (mem_closeStep.mp hz).2 with hz | ⟨x, hx, hz'⟩
    · exact hz
    · exact hc x hx z hz' (mem_closeStep.mp hz).1
  intro x hx y hy hyn
  exact mem_closeStep.mpr ⟨hyn, .inl (hc x (hsub x hx) y hy hyn)⟩

theorem close_closed_of_closed {n : Nat} {step : Nat → List Nat} :
    ∀ (k : Nat) (S : List Nat), Closed n step S → Closed n step (close n step k S)
  | 0, _, hc => hc
  | k + 1, S, hc =>
    close_closed_of_closed k (closeStep n step S) (closeStep_closed hc)

/-- A set that is not closed grows in one round. -/
theorem closeStep_grows {n : Nat} {step : Nat → List Nat} {S : List Nat}
    (hnd : S.Nodup) (hlt : ∀ x ∈ S, x < n) (hc : ¬ Closed n step S) :
    S.length < (closeStep n step S).length := by
  have hex : ∃ x ∈ S, ∃ y ∈ step x, y < n ∧ y ∉ S := by
    refine Classical.byContradiction fun hne => hc ?_
    intro x hx y hy hyn
    exact Classical.byContradiction fun hyS => hne ⟨x, hx, y, hy, hyn, hyS⟩
  obtain ⟨x, hx, y, hy, hyn, hyS⟩ := hex
  have hyin : y ∈ closeStep n step S := mem_closeStep.mpr ⟨hyn, .inr ⟨x, hx, hy⟩⟩
  have hnd' : (y :: S).Nodup := List.nodup_cons.mpr ⟨hyS, hnd⟩
  have hsub : (y :: S) ⊆ closeStep n step S := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hyin
    · exact mem_closeStep.mpr ⟨hlt z hz, .inl hz⟩
  have := hnd'.length_le_of_subset hsub
  simp only [List.length_cons] at this
  omega

/-- Enough rounds close the set. -/
theorem close_closed {n : Nat} {step : Nat → List Nat} :
    ∀ (k : Nat) (S : List Nat), S.Nodup → (∀ x ∈ S, x < n) → n + 1 ≤ S.length + k →
      Closed n step (close n step k S)
  | 0, S, hnd, hlt, hk => by
    exfalso
    have hsub : S ⊆ List.range n := fun x hx => List.mem_range.mpr (hlt x hx)
    have := hnd.length_le_of_subset hsub
    simp only [List.length_range] at this
    omega
  | k + 1, S, hnd, hlt, hk => by
    by_cases hc : Closed n step S
    · exact close_closed_of_closed (k + 1) S hc
    · have hg := closeStep_grows hnd hlt hc
      exact close_closed k (closeStep n step S) (closeStep_nodup n step S) closeStep_lt (by omega)

/-! ## The search -/

/-- The search finds only blocks that a path of edges reaches. -/
theorem Prog.search_sound (prog : Prog) {step : Nat → List Nat} {init : List Nat} {y : Nat}
    (h : y ∈ prog.search step init) : ∃ x ∈ init, Star step x y := by
  unfold Prog.search at h
  refine close_inv (fun z => ∃ x ∈ init, Star step x z) ?_ _ _ ?_ y h
  · rintro z ⟨x, hx, hxz⟩ w hw
    exact ⟨x, hx, hxz.tail hw⟩
  · intro z hz
    rcases (mem_closeStep.mp hz).2 with hz | ⟨x, hx, hz⟩
    · exact ⟨z, hz, .refl z⟩
    · exact ⟨x, hx, .head hz (.refl z)⟩

/-- A path of edges inside the blocks is found, from a start inside them. -/
theorem Prog.search_complete (prog : Prog) {step : Nat → List Nat} {init : List Nat}
    (hinit : ∀ x ∈ init, x < prog.n) (hstep : ∀ x, ∀ y ∈ step x, y < prog.n)
    {x y : Nat} (hx : x ∈ init) (h : Star step x y) : y ∈ prog.search step init := by
  unfold Prog.search
  have hclosed : Closed prog.n step (close prog.n step (prog.n + 1) (closeStep prog.n step init)) :=
    close_closed (prog.n + 1) _ (closeStep_nodup _ _ _) closeStep_lt (by omega)
  have hx' : ∀ x, x ∈ init → x ∈ close prog.n step (prog.n + 1) (closeStep prog.n step init) :=
    fun x hx => close_keeps _ _ x (mem_closeStep.mpr ⟨hinit x hx, .inl hx⟩) (hinit x hx)
  have : ∀ x y, Star step x y →
      x ∈ close prog.n step (prog.n + 1) (closeStep prog.n step init) →
      y ∈ close prog.n step (prog.n + 1) (closeStep prog.n step init) := by
    intro x y hxy
    induction hxy with
    | refl => exact id
    | head hs _ ih => exact fun hx => ih (hclosed _ hx _ hs (hstep _ _ hs))
  exact this x y h (hx' x hx)

/-! ## What `Prog.wf` gives -/

structure Prog.WfFacts (prog : Prog) : Prop where
  pos : 0 < prog.n
  entry : prog.preds 0 = []
  alloc0 : prog.opAt (0, 0) = .alloc
  predsLt : ∀ b, ∀ p ∈ prog.preds b, p < prog.n
  allocOnly : ∀ b i, prog.opAt (b, i) = .alloc → b = 0 ∧ i = 0
  reach : ∀ b, b < prog.n → Star prog.succs 0 b

theorem Prog.wf_facts (prog : Prog) (h : prog.wf = true) : prog.WfFacts := by
  simp only [Prog.wf, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.isEmpty_iff, Bool.or_eq_true, List.contains_iff_mem, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
  · intro b p hp
    by_cases hb : b < prog.n
    · exact ((h4 b hb).1) p hp
    · simp [Prog.preds, List.getElem?_eq_none (by simpa [Prog.n] using hb)] at hp
  · intro b i hi
    by_cases hb : b < prog.n
    · by_cases hl : i < prog.len b
      · have := (h4 b hb).2 i hl
        rcases this with h | h
        · exact absurd hi h
        · exact h
      · simp [Prog.opAt, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simpa [Prog.len] using hl)] at hi
    · simp [Prog.opAt, Prog.ops, List.getElem?_eq_none (by simpa [Prog.n] using hb)] at hi
  · intro b hb
    obtain ⟨x, hx, hxb⟩ := Prog.search_sound prog (h5 b hb)
    simp only [List.mem_singleton] at hx
    subst hx
    exact hxb

end Molint.ResultZeroEscape
