import Molint.Pairing.Sound

/-!
# What the rule does not report

A value from outside the function, a call's result or a parameter, is not
a nil value. A check on the way can make it one (`u == nil`, then it is
`nilChecked` in a run), and nothing else can. The second result is bad
only when it is the nil error or `true`; an error made from a concrete
value, `false`, and a value from outside are not.

Soundness already says that a report needs a run that returns a nil
pointer with the bad constant. These theorems say it the other way round,
as what the rule is silent on, so that a change which made it guess at an
unknown value would break a theorem, not only a fixture.
-/

namespace Molint.Pairing

theorem edgeLoop_false (rec : List Key → Alt → SRef → Bool × List Key) (prog : Prog)
    (blk : Nat) (p : Alt) (g : SRef) (ks : List Nat)
    (h : ∀ k ∈ ks, ∀ s, (rec s (p.step prog blk k) (g.step prog blk k)).1 = false) :
    ∀ seen, (edgeLoop rec prog blk p g ks seen).1 = false := by
  induction ks with
  | nil => intro seen; simp [edgeLoop]
  | cons k ks ih =>
    intro seen
    simp only [edgeLoop]
    have hk := h k (by simp) seen
    simp only [hk, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun k' hk' => h k' (List.mem_cons_of_mem _ hk')) _

/-- The settled pair of a pair that no `u == nil` check touches is the pair
itself. -/
theorem settle_of_not_isNil {a : Alt} (h : a.check ≠ .isNil) :
    a.settle = (a, a.check == .notNil) := by
  obtain ⟨ref, check, flag⟩ := a
  cases check <;> simp_all [Alt.settle]

/-- **A pointer that is `&T{}` or from outside is not reported**, whatever
the second result and the rest of the program are, so long as no
`u == nil` check is on it. -/
theorem silent_pointer_not_nil (prog : Prog) :
    ∀ (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef),
      (∀ z, p.ref ≠ .phi z) → p.ref ≠ .nilC → p.flag = false → p.check ≠ .isNil →
      (pairGo prog fuel seen p g).1 = false := by
  intro fuel
  induction fuel with
  | zero => intro seen p g _ _ _ _; simp [pairGo]
  | succ fuel ih =>
    intro seen p g hp hn hf hc
    simp only [pairGo, settle_of_not_isNil hc]
    cases hck : (p.check == .notNil)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb : prog.pairBlock p g with
      | none =>
        have : p.isBad = false := by
          unfold Alt.isBad
          simp [hf, hn]
        simp [this]
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
        · simp [hk]
        · simp only [hk, ite_false]
          refine edgeLoop_false _ prog blk p g _ ?_ _
          intro k _ s
          rw [Alt.step_const prog hp]
          exact ih s p _ hp hn hf hc
    · simp

/-- **A second result that is `false`, a good error, or from outside is not
reported**, whatever the pointer is. -/
theorem silent_second_not_bad (prog : Prog) :
    ∀ (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef),
      (g = .good ∨ g = .out) → (pairGo prog fuel seen p g).1 = false := by
  intro fuel
  induction fuel with
  | zero => intro seen p g _; simp [pairGo]
  | succ fuel ih =>
    intro seen p0 g hg
    have hnp : ∀ z, g ≠ .phi z := by rintro z rfl; rcases hg with h | h <;> cases h
    simp only [pairGo]
    rcases hs : p0.settle with ⟨p, nn⟩
    simp only
    cases nn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb : prog.pairBlock p g with
      | none =>
        have : g.isBad = false := by rcases hg with rfl | rfl <;> rfl
        simp [this]
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
        · simp [hk]
        · simp only [hk, ite_false]
          refine edgeLoop_false _ prog blk p g _ ?_ _
          intro k _ s
          rw [SRef.step_const prog hnp]
          exact ih s _ g hg
    · simp

/-- The rule's verdict on the return of `prog`, at depth `fuel`, is false
when the returned pointer is `&T{}` or from outside and no `u == nil`
holds at the return. -/
theorem Prog.silent_pointer_outside {prog : Prog}
    (hp : prog.retP = .lit ∨ prog.retP = .out) (hc : prog.retCheck ≠ .isNil) :
    prog.reports = false := by
  unfold Prog.reports
  refine silent_pointer_not_nil prog _ _ _ _ ?_ ?_ rfl hc <;> rcases hp with h | h <;> simp [h]

/-- A return whose second result is `false`, a good error, or from outside
is never reported. -/
theorem Prog.silent_second_outside {prog : Prog}
    (hg : prog.retS = .good ∨ prog.retS = .out) : prog.reports = false := by
  unfold Prog.reports
  exact silent_second_not_bad prog _ _ _ _ hg

/-- No second value of the program is bad. -/
def Prog.NoBad (prog : Prog) : Prop :=
  prog.retS ≠ .bad ∧ ∀ b e, e ∈ prog.edges b → e.sop ≠ .bad

theorem silent_no_bad {prog : Prog} (hn : prog.NoBad) :
    ∀ (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef), g ≠ .bad →
      (pairGo prog fuel seen p g).1 = false := by
  intro fuel
  induction fuel with
  | zero => intro seen p g _; simp [pairGo]
  | succ fuel ih =>
    intro seen p0 g hg
    simp only [pairGo]
    rcases hs : p0.settle with ⟨p, nn⟩
    simp only
    cases nn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb : prog.pairBlock p g with
      | none =>
        have : g.isBad = false := by cases g <;> simp_all [SRef.isBad]
        simp [this]
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
        · simp [hk]
        · simp only [hk, ite_false]
          refine edgeLoop_false _ prog blk p g _ ?_ _
          intro k hk' s
          have hlt : k < (prog.edges blk).length := List.mem_range.mp hk'
          have hek : (prog.edges blk)[k]? = some (prog.edges blk)[k] :=
            List.getElem?_eq_getElem hlt
          refine ih s _ _ ?_
          cases g with
          | phi z =>
            by_cases hz : z = blk
            · subst hz
              rw [SRef.step_phi prog rfl hek]
              exact hn.2 _ _ (List.getElem_mem hlt)
            · simp [SRef.step, hz, hg]
          | _ => simp_all [SRef.step]
    · simp

/-- **A program that has no bad second value is never reported.** -/
theorem Prog.silent_no_bad {prog : Prog} (hn : prog.NoBad) : prog.reports = false := by
  unfold Prog.reports
  exact Molint.Pairing.silent_no_bad hn _ _ _ _ hn.1

/-- No pointer value of the program is the nil constant, and no `u == nil`
check is in it: the only nils the rule reports. -/
def Prog.NoNil (prog : Prog) : Prop :=
  prog.retP ≠ .nilC ∧ prog.retCheck ≠ .isNil ∧
    ∀ b e, e ∈ prog.edges b → e.uop ≠ .nilC ∧ e.ucheck ≠ .isNil

theorem silent_no_nil {prog : Prog} (hn : prog.NoNil) :
    ∀ (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef), p.ref ≠ .nilC →
      p.check ≠ .isNil → p.flag = false → (pairGo prog fuel seen p g).1 = false := by
  intro fuel
  induction fuel with
  | zero => intro seen p g _ _ _; simp [pairGo]
  | succ fuel ih =>
    intro seen p g hn' hc hf
    simp only [pairGo, settle_of_not_isNil hc]
    cases hck : (p.check == .notNil)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      cases hb : prog.pairBlock p g with
      | none =>
        have : p.isBad = false := by
          unfold Alt.isBad
          simp [hf, hn']
        simp [this]
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
        · simp [hk]
        · simp only [hk, ite_false]
          refine edgeLoop_false _ prog blk p g _ ?_ _
          intro k hk' s
          have hlt : k < (prog.edges blk).length := List.mem_range.mp hk'
          have hek : (prog.edges blk)[k]? = some (prog.edges blk)[k] :=
            List.getElem?_eq_getElem hlt
          refine ih s _ _ ?_ ?_ ?_
          all_goals
            cases hr : p.ref with
            | phi z =>
              by_cases hz : z = blk
              · subst hz
                rw [Alt.step_phi prog hr hek]
                first
                  | exact (hn.2.2 _ _ (List.getElem_mem hlt)).1
                  | exact (hn.2.2 _ _ (List.getElem_mem hlt)).2
                  | exact hf
              · simp_all [Alt.step]
            | _ => simp_all [Alt.step]
    · simp

/-- **A program with no nil constant and no `u == nil` check is never
reported**: a value from outside is not a nil value. -/
theorem Prog.silent_no_nil {prog : Prog} (hn : prog.NoNil) : prog.reports = false := by
  unfold Prog.reports
  exact Molint.Pairing.silent_no_nil hn _ _ _ _ hn.1 hn.2.1 rfl

end Molint.Pairing
