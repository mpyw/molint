import Molint.Memory.Wf

/-!
# When the rule is silent

The rule never reports these programs, whatever the graph and its loops:

* a pointer that is a load of a variable that is not followed, with no
  check on it (`silent_unfollowed_pointer`), and the second result that is
  one (`silent_unfollowed_second`): the load is a value from outside, which
  `design/rules.md` does not follow;
* a second result that is a load of a variable that nothing but good values
  and values from outside are stored into (`silent_quiet_second`): a good
  store, or a store from outside, never brings the bad constant.

The proofs follow the rule's recursion: a call returns false when no step
of it can reach a leaf that is true.
-/

namespace Molint.Memory

open Molint.Pairing (Check)

/-- `firstTrue` is false when no element of the list gives true. -/
theorem firstTrue_false {α : Type} {step : List Key → α → Bool × List Key} {l : List α}
    (h : ∀ x ∈ l, ∀ ks, (step ks x).1 = false) :
    ∀ ks, (firstTrue step l ks).1 = false := by
  induction l with
  | nil => intro ks; simp [firstTrue]
  | cons x xs ih =>
    intro ks
    have hx := h x (List.mem_cons_self ..)
    simp only [firstTrue, hx]
    simpa using ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _

theorem predsLoop_false {rec : WState → Nat → List WState → List Key → Bool × List WState × List Key}
    {s : WState} {len : Nat → Nat}
    (h : ∀ n m ws ks, (rec n m ws ks).1 = false) :
    ∀ ps ws ks, (predsLoop rec s len ps ws ks).1 = false := by
  intro ps
  induction ps with
  | nil => intro ws ks; simp [predsLoop]
  | cons p ps ih =>
    intro ws ks
    simp only [predsLoop]
    split
    · exact ih ws ks
    · simp only [h, Bool.false_eq_true, ite_false]
      exact ih _ _

theorem walkFrom_false {prog : Prog} {la ea : Var} {el : Pos}
    {judge : List Key → Bool → Pos → Pos → Bool × List Key}
    (h : ∀ ks o a b, (judge ks o a b).1 = false) :
    ∀ f s end_ ws ks, (prog.walkFrom la ea el judge f s end_ ws ks).1 = false := by
  intro f
  induction f with
  | zero => intros; simp [Prog.walkFrom]
  | succ f ih =>
    intro s end_ ws ks
    simp only [Prog.walkFrom]
    split
    · simp [h]
    · exact predsLoop_false (fun n m ws ks => ih n m ws ks) _ _ _

theorem pairStores_false {prog : Prog} {judge : List Key → Bool → Pos → Pos → Bool × List Key}
    (h : ∀ ks o a b, (judge ks o a b).1 = false) (pl gl : Pos) (ks : List Key) :
    (prog.pairStores judge pl gl ks).1 = false := by
  have hs : ∀ la ea ll el (j : List Key → Bool → Pos → Pos → Bool × List Key),
      (∀ ks o a b, (j ks o a b).1 = false) → ∀ ks, (prog.storesFrom la ea ll el j ks).1 = false := by
    intro la ea ll el j hj ks
    simp only [Prog.storesFrom]
    exact walkFrom_false hj _ _ _ _ _
  unfold Prog.pairStores
  have h1 : (if (!prog.loadBefore pl gl) = true then prog.storesFrom .u .s pl gl judge ks
      else (false, ks)).1 = false := by
    split
    · exact hs _ _ _ _ _ h _
    · rfl
  generalize hr : (if (!prog.loadBefore pl gl) = true then prog.storesFrom .u .s pl gl judge ks
      else (false, ks)) = r1 at h1 ⊢
  simp only [h1, Bool.false_eq_true, ite_false]
  split
  · exact hs _ _ _ _ _ (fun ks o a b => h ks o b a) _
  · rfl

theorem edgeLoop_false {rec : List Key → Alt → SRef → Bool × List Key} {prog : Prog} {blk : Nat}
    {p : Alt} {g : SRef} {ks : List Nat}
    (h : ∀ k ∈ ks, ∀ pa ∈ prog.stepP blk k p, ∀ ga ∈ prog.stepS blk k g, ∀ seen,
      (rec seen pa ga).1 = false) :
    ∀ seen, (edgeLoop rec prog blk p g ks seen).1 = false := by
  unfold edgeLoop
  refine firstTrue_false (fun k hk seen => ?_)
  exact firstTrue_false (fun pa hpa seen => firstTrue_false (fun ga hga seen => h k hk pa hpa ga hga seen) _) _

theorem isP_unfollowed {prog : Prog} (hf : prog.fu = false) :
    ∀ f vis lv b i, prog.isP f vis lv (.load b i) .absent = false := by
  intro f vis lv b i
  cases f <;> simp [Prog.isP, hf]

theorem isS_unfollowed {prog : Prog} (hf : prog.fs = false) :
    ∀ f vis lv b i, prog.isS f vis lv (.load b i) = false := by
  intro f vis lv b i
  cases f <;> simp [Prog.isS, hf]

/-- **A pointer that is a load of a variable that is not followed is never
reported**, whatever the second result is. -/
theorem pairGo_unfollowed_pointer {prog : Prog} (hf : prog.fu = false) :
    ∀ later fuel seen (a : Alt) g, (∃ b i, a.ref = .load b i) → a.check = .absent → a.flag = false →
      (pairGo prog later fuel seen a g).1 = false := by
  intro later fuel
  induction fuel generalizing later with
  | zero => intros; simp [pairGo]
  | succ f ih =>
    intro seen a g ⟨b, i, hr⟩ hc hfl
    have hs : a.settle = (a, false) := by simp [Alt.settle, hc]
    have hstep : ∀ blk k, prog.stepP blk k a = [a] := by
      intro blk k
      simp [Prog.stepP, hr, hf]
    unfold pairGo
    simp only [hs, Bool.false_eq_true, ite_false]
    cases g with
    | phi z =>
      simp only [Prog.pairBlock, hr, blockOf]
      split
      · simp
      · exact edgeLoop_false (fun k _ pa hpa ga _ seen => by
          rw [hstep] at hpa
          simp only [List.mem_singleton] at hpa
          subst hpa
          exact ih _ _ _ _ ⟨b, i, hr⟩ hc hfl) _
    | _ =>
      simp only [Prog.pairBlock, blockOf, hr, Prog.followedP, hf]
      simp [Prog.badP, hr, isP_unfollowed hf, hfl]

theorem silent_unfollowed_pointer {prog : Prog} (hf : prog.fu = false) {b i : Nat}
    (hp : prog.retP = .load b i) (hc : prog.retCheck = .absent) : prog.reports = false := by
  unfold Prog.reports
  exact pairGo_unfollowed_pointer hf _ _ _ _ _ ⟨b, i, hp⟩ hc rfl

/-- **A second result that is a load of a variable that is not followed is
never reported**, whatever the pointer is. -/
theorem pairGo_unfollowed_second {prog : Prog} (hf : prog.fs = false) :
    ∀ later fuel seen (a : Alt) b i, (pairGo prog later fuel seen a (.load b i)).1 = false := by
  intro later fuel
  induction fuel generalizing later with
  | zero => intros; simp [pairGo]
  | succ f ih =>
    intro seen a b i
    have hstep : ∀ blk k, prog.stepS blk k (.load b i) = [.load b i] := by
      intro blk k
      simp [Prog.stepS, hf]
    unfold pairGo
    dsimp only
    cases hs : a.settle with
    | mk p stop =>
      cases stop with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hb : prog.pairBlock later p (.load b i) with
        | some blk =>
          simp only []
          split
          · simp
          · exact edgeLoop_false (fun k _ pa hpa ga hga seen => by
              rw [hstep] at hga
              simp only [List.mem_singleton] at hga
              subst hga
              exact ih _ _ _ _ _) _
        | none =>
          simp [Prog.followedS, hf, Prog.badS, isS_unfollowed hf]

theorem silent_unfollowed_second {prog : Prog} (hf : prog.fs = false) {b i : Nat}
    (hs : prog.retS = .load b i) : prog.reports = false := by
  unfold Prog.reports
  rw [hs]
  exact pairGo_unfollowed_second hf _ _ _ _ _ _

/-- Every store into the second result, and its `Alloc`, brings a good value
or one from outside. -/
def Prog.quietS (prog : Prog) : Bool :=
  prog.blocks.all fun blk => blk.events.all fun e =>
    match e.intoS with
    | none => true
    | some .good => true
    | some .out => true
    | some _ => false

theorem storedS_quiet {prog : Prog} (hq : prog.quietS = true) {d : Pos} {op : SRef}
    (h : prog.storedS d = some op) : op = .good ∨ op = .out := by
  unfold Prog.storedS Prog.eventAt Prog.events at h
  cases hb : prog.blocks[d.blk]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb, Option.bind_eq_some_iff] at h
    obtain ⟨e, he, hop⟩ := h
    have hmem : e ∈ blk.events := List.mem_of_getElem? he
    have hblk : blk ∈ prog.blocks := List.mem_of_getElem? hb
    unfold Prog.quietS at hq
    simp only [List.all_eq_true] at hq
    have := hq blk hblk e hmem
    rw [hop] at this
    cases op <;> simp_all

/-- What a second result may be, when the rule starts from a load of a quiet
variable: a good value, a value from outside, or a load. -/
def SRef.quiet : SRef → Prop
  | .good => True
  | .out => True
  | .load _ _ => True
  | _ => False

theorem isS_quiet {prog : Prog} (hq : prog.quietS = true) :
    ∀ f vis lv g, g.quiet → prog.isS f vis lv g = false := by
  intro f vis lv g hg
  cases f with
  | zero => simp [Prog.isS]
  | succ f =>
    cases g <;> simp only [SRef.quiet] at hg
    · simp [Prog.isS]
    · simp [Prog.isS]
    · simp only [Prog.isS]
      split
      · rfl
      simp only [Bool.and_eq_false_imp, List.any_eq_false, Bool.not_eq_true]
      intro _ d _
      cases hd : prog.storedS d with
      | none => rfl
      | some op =>
        rcases storedS_quiet hq hd with rfl | rfl <;> cases f <;> simp [Prog.isS]

theorem stepS_quiet {prog : Prog} (hq : prog.quietS = true) {blk k : Nat} {g ga : SRef}
    (hg : g.quiet) (h : ga ∈ prog.stepS blk k g) : ga.quiet := by
  cases g <;> simp only [SRef.quiet] at hg
  · simp only [Prog.stepS, List.mem_singleton] at h; subst h; trivial
  · simp only [Prog.stepS, List.mem_singleton] at h; subst h; trivial
  · simp only [Prog.stepS] at h
    split at h
    · simp only [List.mem_filterMap] at h
      obtain ⟨d, _, hd⟩ := h
      rcases storedS_quiet hq hd with rfl | rfl <;> trivial
    · simp only [List.mem_singleton] at h; subst h; trivial

/-- **A second result that is a load of a variable that nothing but good
values and values from outside are stored into is never reported.** -/
theorem pairGo_quiet_second {prog : Prog} (hq : prog.quietS = true) :
    ∀ later fuel seen (a : Alt) g, g.quiet → (pairGo prog later fuel seen a g).1 = false := by
  intro later fuel
  induction fuel generalizing later with
  | zero => intros; simp [pairGo]
  | succ f ih =>
    intro seen a g hg
    unfold pairGo
    dsimp only
    cases hs : a.settle with
    | mk p stop =>
      cases stop with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        cases hb : prog.pairBlock later p g with
        | some blk =>
          simp only []
          split
          · simp
          · exact edgeLoop_false (fun k _ pa _ ga hga seen => ih _ _ _ _ (stepS_quiet hq hg hga)) _
        | none =>
          simp only []
          split
          · split
            · rfl
            exact pairStores_false (fun ks o pd gd => by
              cases hu : prog.storedU pd with
              | none => simp
              | some pu =>
                cases hv : prog.storedS gd with
                | none => simp
                | some sop =>
                  dsimp only
                  split
                  · rcases storedS_quiet hq hv with rfl | rfl <;>
                      exact ih _ _ _ _ (by trivial)
                  · rcases storedS_quiet hq hv with rfl | rfl <;>
                      exact ih _ _ _ _ (by trivial)) _ _ _
          · simp [Prog.badS, isS_quiet hq _ _ _ _ hg]

theorem silent_quiet_second {prog : Prog} (hq : prog.quietS = true) {b i : Nat}
    (hs : prog.retS = .load b i) : prog.reports = false := by
  unfold Prog.reports
  rw [hs]
  exact pairGo_quiet_second hq _ _ _ _ _ (by trivial)

end Molint.Memory
