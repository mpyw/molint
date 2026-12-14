import Molint.Pairing.Sound

/-!
# Completeness of the pairing rule: no run is missed

`Prog.reports_sound` says a report is true. This file says the rule misses
nothing: every run that returns a nil pointer that the rule reports, with
the bad constant as the second result, is reported. So on a program that
passes `Prog.wf`, `prog.reports` holds exactly when some run returns the
pair (`Prog.reports_iff`).

The proof has two halves, and neither reads the other.

1. **A run gives a chain of steps** (`reaches_of_run`). `Reaches` says the
   rule's steps, with no `seen` set and no fuel: settle the pair, and either
   both values are constants and bad, or take one edge of the block of a φ
   and read the pair there. A run that returns the pair stands in the return
   block, entered by an edge. The latest visit of each φ it reads names the
   edge, and the run before that visit is shorter. So the run's visits are
   the chain, by induction on their number.
2. **The search finds a chain** (`pairGo_complete`). `pairGo` prunes a pair
   it has seen, and it stops at `Prog.fuel`. A chain exists, so the search
   must not prune it away, and must not run out. The proof shows that a
   search that returns `false` leaves a set of pairs that is closed under
   the steps, so no chain leaves it, and that the fuel is never used up,
   since each deeper call adds a pair that is new.

`Prog.wf` gives each step: that both φ-nodes are of one block (so one edge
reads both), and that every block that a φ-node's value comes from can be
reached. The first half needs no assumption on checks. A dead check makes
a run impossible, which only means the claim is about fewer runs.
-/

namespace Molint.Pairing

/-! ## The steps of the rule, as a relation -/

/-- A pair, settled, is a report: or it takes one edge of its block, and the
pair read along that edge is a report. -/
inductive Reaches (prog : Prog) : Alt → SRef → Prop where
  | done {p0 p : Alt} {g : SRef} : p0.settle = (p, false) → blockOf p g = none →
      p.isBad = true → g.isBad = true → Reaches prog p0 g
  | step {p0 p : Alt} {g : SRef} {blk k : Nat} : p0.settle = (p, false) →
      blockOf p g = some blk → k < (prog.edges blk).length →
      Reaches prog (p.step prog blk k) (g.step prog blk k) → Reaches prog p0 g

/-! ## From a run to a chain -/

theorem settle_stop {a a' : Alt} (h : a.settle = (a', true)) : a.check = .notNil := by
  obtain ⟨ref, check, flag⟩ := a
  cases check <;> cases ref <;> simp_all [Alt.settle]

/-- A check that `u != nil` held leaves no nil to report. -/
theorem notNil_not_reported {prog : Prog} {path : List Visit} {a : Alt}
    (h : a.check = .notNil) : ¬ a.Reported prog path := by
  rintro ⟨v, hv, hr⟩
  unfold Alt.eval at hv
  simp only [h] at hv
  cases ho : evalP prog path a.ref with
  | none => simp [ho] at hv
  | some w =>
    cases w <;> cases hf : a.flag <;> simp [ho, hf, Check.apply] at hv <;>
      (subst hv; simp [PV.reportable] at hr)

/-- Settling a check reads the same nil: what the pair as it was read
reports, the settled pair reports. -/
theorem reported_settle {prog : Prog} {path : List Visit} {a a' : Alt}
    (h : a.settle = (a', false)) (hr : a.Reported prog path) : a'.Reported prog path := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨hc, ⟨z, hz⟩, rfl⟩ | ⟨hc, hnp, rfl⟩
  · exact hr
  · obtain ⟨v, hv, hrep⟩ := hr
    refine ⟨v, ?_, hrep⟩
    unfold Alt.eval at hv ⊢
    simp only [hz, hc, bind_absent] at hv ⊢
    cases ho : evalP prog path (.phi z) with
    | none => simp [ho] at hv
    | some w =>
      simp only [ho, Option.bind_some] at hv ⊢
      cases hf : a.flag
      · simpa [hf] using hv
      · simpa [hf, isNil_idem] using hv
  · exact ⟨.nilC, by cases hf : a.flag <;> simp [Alt.eval, evalP, Check.apply], rfl⟩

/-- A settled pair with no φ-node in it is bad when the run reports it. -/
theorem isBad_of_reported {prog : Prog} {path : List Visit} {p : Alt}
    (hc : p.check = .absent) (hnp : ∀ z, p.ref ≠ .phi z) (hr : p.Reported prog path) :
    p.isBad = true := by
  obtain ⟨v, hv, hrep⟩ := hr
  unfold Alt.isBad
  rcases hr' : p.ref with _ | _ | _ | z
  · simp
  · exfalso
    cases hf : p.flag <;> simp [Alt.eval, hr', hc, evalP, Check.apply, hf] at hv <;>
      (subst hv; simp [PV.reportable] at hrep)
  · cases hf : p.flag
    · simp [Alt.eval, hr', hc, evalP, Check.apply, hf] at hv
      subst hv
      simp [PV.reportable] at hrep
    · simp [PRef.mayBeNil]
  · exact absurd hr' (hnp z)

theorem isBad_of_run {g : SRef} (hnp : ∀ z, g ≠ .phi z) {prog : Prog} {path : List Visit}
    (h : evalS prog path g = some .bad) : g.isBad = true := by
  cases g with
  | phi z => exact absurd rfl (hnp z)
  | bad => rfl
  | good => cases path <;> simp [evalS] at h
  | out => cases path <;> simp [evalS] at h

/-- The latest visit to `z` that a φ-node's value is read from. -/
theorem visit_of_evalP {prog : Prog} {z : Nat} {w : PV} :
    ∀ (path : List Visit), evalP prog path (.phi z) = some w →
      ∃ ext k rest, path = ext ++ ⟨z, k⟩ :: rest ∧ (∀ x ∈ ext, x.blk ≠ z)
  | [], h => by simp [evalP] at h
  | v :: rest, h => by
    by_cases hb : v.blk = z
    · refine ⟨[], v.k, rest, ?_, by simp⟩
      rcases v with ⟨b, k⟩
      simp_all
    · obtain ⟨ext, k, rest', hp, hne⟩ := visit_of_evalP rest (by simpa [evalP, hb] using h)
      refine ⟨v :: ext, k, rest', by simp [hp], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hne x hx

theorem visit_of_evalS {prog : Prog} {z : Nat} {w : SV} :
    ∀ (path : List Visit), evalS prog path (.phi z) = some w →
      ∃ ext k rest, path = ext ++ ⟨z, k⟩ :: rest ∧ (∀ x ∈ ext, x.blk ≠ z)
  | [], h => by simp [evalS] at h
  | v :: rest, h => by
    by_cases hb : v.blk = z
    · refine ⟨[], v.k, rest, ?_, by simp⟩
      rcases v with ⟨b, k⟩
      simp_all
    · obtain ⟨ext, k, rest', hp, hne⟩ := visit_of_evalS rest (by simpa [evalS, hb] using h)
      refine ⟨v :: ext, k, rest', by simp [hp], ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hne x hx

/-- A run's earlier part is a run. -/
theorem Valid.suffix {prog : Prog} : ∀ (ext rest : List Visit),
    Valid prog (ext ++ rest) → Valid prog rest
  | [], _, h => h
  | _ :: ext, rest, h => by
    cases h with
    | cons hv _ => exact Valid.suffix ext rest hv

/-- What a visit to `blk` by its `k`-th edge says of where the run stood. -/
theorem Valid.visit_pred {prog : Prog} {blk k : Nat} {rest : List Visit} {e : Edge}
    (hv : Valid prog (⟨blk, k⟩ :: rest)) (he : (prog.edges blk)[k]? = some e) :
    Valid prog rest ∧ e.pred = here rest := by
  cases hv with
  | cons hv' h =>
    obtain ⟨e', he', hp⟩ := h
    have : e' = e := by simp_all
    subst this
    exact ⟨hv', hp⟩

/-- Reading the pair along the latest visit to its block is reading the
stepped pair where the run stood before it. -/
theorem eval_step_phi {prog : Prog} {blk k : Nat} {e : Edge} {p : Alt} (ext rest : List Visit)
    (hne : ∀ x ∈ ext, x.blk ≠ blk) (hr : p.ref = .phi blk) (hc : p.check = .absent)
    (he : (prog.edges blk)[k]? = some e) :
    p.eval prog (ext ++ ⟨blk, k⟩ :: rest) = (p.step prog blk k).eval prog rest := by
  rw [Alt.step_phi prog hr he]
  unfold Alt.eval
  simp only [hr, hc, bind_absent, evalP_append_avoid prog ext _ hne, evalP_visit prog rest he]

theorem eval_step_const {prog : Prog} {blk k : Nat} {p : Alt} (path rest : List Visit)
    (hr : ∀ z, p.ref ≠ .phi z) :
    p.eval prog path = (p.step prog blk k).eval prog rest := by
  rw [Alt.step_const prog hr]
  unfold Alt.eval
  rw [evalP_const prog path rest hr]

/-- Settling is not stopping, and the settled pair keeps the run's value. -/
theorem settle_of_run {prog : Prog} {path : List Visit} {p0 : Alt}
    (h : p0.Reported prog path) : ∃ p, p0.settle = (p, false) ∧ p.Reported prog path := by
  rcases hs : p0.settle with ⟨p, nn⟩
  cases nn
  · exact ⟨p, rfl, reported_settle hs h⟩
  · exact absurd h (notNil_not_reported (settle_stop hs))

theorem eval_some {prog : Prog} {path : List Visit} {a : Alt} {v : PV}
    (h : a.eval prog path = some v) : ∃ w, evalP prog path a.ref = some w := by
  unfold Alt.eval at h
  cases ho : evalP prog path a.ref with
  | none => simp [ho] at h
  | some w => exact ⟨w, rfl⟩

/-- **A run that returns the pair is a chain of the rule's steps.** The run
stands where the pair is read, and holds a nil that the rule reports and
the bad constant. The graph passes `Prog.wf`. -/
theorem reaches_of_run {prog : Prog} (hwf : prog.wf = true) (path : List Visit) (p0 : Alt)
    (g : SRef) (hv : Valid prog path) (hpos : Pos prog (here path) p0 g)
    (hr : p0.Reported prog path) (hg : evalS prog path g = some .bad) :
    Reaches prog p0 g := by
  obtain ⟨p, hs, hrp⟩ := settle_of_run hr
  have hcheck : p.check = .absent := settle_absent hs
  have hposs : Pos prog (here path) p g := hpos.settle hs
  cases hb : blockOf p g with
  | none =>
    obtain ⟨hnpg, hnpp⟩ := blockOf_none hb
    exact .done hs hb (isBad_of_reported hcheck hnpp hrp) (isBad_of_run hnpg hg)
  | some blk =>
    obtain ⟨hp, hg', hone⟩ := blockOf_cases hb hposs.coh
    have hvisit : ∃ ext k rest, path = ext ++ ⟨blk, k⟩ :: rest ∧ ∀ x ∈ ext, x.blk ≠ blk := by
      rcases hone with h | h
      · obtain ⟨v, hv1, -⟩ := hrp
        obtain ⟨w, hw⟩ := eval_some hv1
        rw [h] at hw
        exact visit_of_evalP path hw
      · rw [h] at hg
        cases hs' : evalS prog path (.phi blk) with
        | none => simp [hs'] at hg
        | some w => exact visit_of_evalS path hs'
    obtain ⟨ext, k, rest, rfl, hne⟩ := hvisit
    obtain ⟨e, he, hpred⟩ : ∃ e, (prog.edges blk)[k]? = some e ∧ True := by
      have hv1 := Valid.suffix ext _ hv
      cases hv1 with
      | cons _ h =>
        obtain ⟨e, he, _⟩ := h
        exact ⟨e, he, trivial⟩
    obtain ⟨hv', hpr⟩ := Valid.visit_pred (Valid.suffix ext _ hv) he
    obtain ⟨hpos', -⟩ := pos_step hwf hposs hb he
    have hlt : k < (prog.edges blk).length := (List.getElem?_eq_some_iff.mp he).1
    have hlen : rest.length < (ext ++ ⟨blk, k⟩ :: rest).length := by
      simp only [List.length_append, List.length_cons]; omega
    refine .step hs hb hlt (reaches_of_run hwf rest _ _ hv' (hpr ▸ hpos') ?_ ?_)
    · obtain ⟨v, hv1, hrep⟩ := hrp
      refine ⟨v, ?_, hrep⟩
      rcases hp with hp | hpn
      · rw [← eval_step_phi ext rest hne hp hcheck he]; exact hv1
      · rw [← eval_step_const (blk := blk) (k := k) _ rest hpn]; exact hv1
    · rcases hg' with hg' | hgn
      · rw [SRef.step_phi prog hg' he]
        rw [hg', evalS_append_avoid prog ext _ hne, evalS_visit prog rest he] at hg
        exact hg
      · rw [SRef.step_const prog hgn]
        rw [evalS_const prog _ rest hgn] at hg
        exact hg
termination_by path.length


/-! ## From a chain to the search

`pairGo` is a depth-first search with a set of the pairs it has entered.
The proof does not follow one chain. It shows what a search that returns
`false` leaves behind: every pair it entered is *closed*, that is, every
pair that a step from it reads is stopped, is a bad-free pair of constants,
or is one that it entered too. Then no chain leaves the set. -/

/-- The pairs a search enters a block with: a pointer, a second result and
whether a φ was checked to be nil. Only the blocks of the program name a
φ-node. -/
def Prog.keys (prog : Prog) : List Key :=
  (([.nilC, .lit, .out] ++ (List.range prog.n).map PRef.phi : List PRef)).flatMap fun r =>
    (([.bad, .good, .out] ++ (List.range prog.n).map SRef.phi : List SRef)).flatMap fun g =>
      [(r, g, false), (r, g, true)]

theorem length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), length_flatMap_const f c l (fun y hy => h y (by simp [hy]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem Prog.keys_length (prog : Prog) : prog.keys.length = 2 * (prog.n + 3) * (prog.n + 3) := by
  have hp : ([.nilC, .lit, .out] ++ (List.range prog.n).map PRef.phi : List PRef).length =
      prog.n + 3 := by simp
  have hs : ([.bad, .good, .out] ++ (List.range prog.n).map SRef.phi : List SRef).length =
      prog.n + 3 := by simp
  have hin : ∀ r : PRef,
      (([.bad, .good, .out] ++ (List.range prog.n).map SRef.phi : List SRef).flatMap fun g =>
        [(r, g, false), (r, g, true)]).length = (prog.n + 3) * 2 := by
    intro r
    rw [length_flatMap_const _ 2 _ (fun g _ => by simp), hs]
  unfold Prog.keys
  rw [length_flatMap_const _ ((prog.n + 3) * 2) _ (fun r _ => hin r), hp]
  rw [Nat.mul_comm 2 (prog.n + 3)]
  exact Nat.mul_comm _ _

theorem Prog.hasU_lt {prog : Prog} {z : Nat} (h : prog.hasU z = true) : z < prog.n := by
  unfold Prog.hasU at h
  cases hz : prog.blocks[z]? with
  | none => simp [hz] at h
  | some blk => exact (List.getElem?_eq_some_iff.mp hz).1

theorem Prog.hasS_lt {prog : Prog} {z : Nat} (h : prog.hasS z = true) : z < prog.n := by
  unfold Prog.hasS at h
  cases hz : prog.blocks[z]? with
  | none => simp [hz] at h
  | some blk => exact (List.getElem?_eq_some_iff.mp hz).1

/-- A pair that the rule needs, read at a block, is one of the program's. -/
theorem Pos.mem_keys {prog : Prog} {c : Nat} {p : Alt} {g : SRef} (h : Pos prog c p g) :
    ((p.ref, g, p.flag) : Key) ∈ prog.keys := by
  have hp := h.placedP
  have hg := h.placedS
  unfold Prog.keys
  simp only [List.mem_flatMap, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range]
  refine ⟨p.ref, ?_, g, ?_, ?_⟩
  · rcases hr : p.ref with _ | _ | _ | z
    · simp
    · simp
    · simp
    · right
      rw [hr] at hp
      simp only [PRef.placed, Bool.and_eq_true] at hp
      exact ⟨z, Prog.hasU_lt hp.1, rfl⟩
  · rcases hr : g with _ | _ | _ | z
    · simp
    · simp
    · simp
    · right
      rw [hr] at hg
      simp only [SRef.placed, Bool.and_eq_true] at hg
      exact ⟨z, Prog.hasS_lt hg.1, rfl⟩
  · cases p.flag <;> simp

/-- The pairs not yet entered. -/
def Prog.rem (prog : Prog) (S : List Key) : Nat :=
  (prog.keys.filter fun κ => decide (κ ∉ S)).length

theorem filter_via {α : Type} {p q : α → Bool} (l : List α) (h : ∀ a, q a = true → p a = true) :
    l.filter q = (l.filter p).filter q := by
  rw [List.filter_filter]
  congr 1
  funext a
  cases hq : q a
  · simp
  · simp [h a hq]

theorem Prog.rem_mono {prog : Prog} {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') :
    prog.rem S' ≤ prog.rem S := by
  unfold Prog.rem
  rw [filter_via prog.keys (p := fun κ => decide (κ ∉ S)) (q := fun κ => decide (κ ∉ S'))]
  · exact List.length_filter_le _ _
  · intro κ hκ
    simp only [decide_eq_true_eq] at hκ ⊢
    exact fun hS => hκ (h κ hS)

theorem Prog.rem_lt {prog : Prog} {S : List Key} {κ : Key} (hk : κ ∈ prog.keys)
    (hn : κ ∉ S) : prog.rem (κ :: S) < prog.rem S := by
  unfold Prog.rem
  rw [filter_via prog.keys (p := fun κ => decide (κ ∉ S)) (q := fun x => decide (x ∉ κ :: S))]
  · rw [List.length_filter_lt_length_iff_exists]
    exact ⟨κ, by simp [hk, hn], by simp⟩
  · intro x hx
    simp only [decide_eq_true_eq, List.mem_cons, not_or] at hx ⊢
    exact hx.2

theorem Prog.rem_nil (prog : Prog) : prog.rem [] = prog.keys.length := by
  simp [Prog.rem]

/-- The pair a key stands for, settled. -/
def Key.alt (κ : Key) : Alt := ⟨κ.1, .absent, κ.2.2⟩

/-- A key that a search can enter a block with. -/
def Key.live (κ : Key) : Prop := blockOf (Key.alt κ) κ.2.1 ≠ none

/-- The search is done with the pair as it is read: it is stopped by a
check, it is a pair of constants that is not bad, or it was entered. -/
def Covered (S : List Key) (p0 : Alt) (g : SRef) : Prop :=
  ∀ p nn, p0.settle = (p, nn) →
    nn = true ∨ (blockOf p g = none ∧ ¬ (p.isBad = true ∧ g.isBad = true)) ∨
      (∃ blk, blockOf p g = some blk ∧ ((p.ref, g, p.flag) : Key) ∈ S)

/-- Every step from the entered pair `κ` reads a pair that is covered. -/
def ClosedKey (prog : Prog) (S : List Key) (κ : Key) : Prop :=
  ∀ blk, blockOf (Key.alt κ) κ.2.1 = some blk → ∀ k, k < (prog.edges blk).length →
    Covered S ((Key.alt κ).step prog blk k) (κ.2.1.step prog blk k)

theorem Covered.mono {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') {p0 : Alt}
    {g : SRef} (hc : Covered S p0 g) : Covered S' p0 g := by
  intro p nn hs
  rcases hc p nn hs with h1 | h1 | ⟨blk, hb, hm⟩
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨blk, hb, h _ hm⟩)

theorem ClosedKey.mono {prog : Prog} {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') {κ : Key}
    (hc : ClosedKey prog S κ) : ClosedKey prog S' κ :=
  fun blk hb k hk => (hc blk hb k hk).mono h

/-- The result of a search: what it adds to `seen`, and what it leaves
closed. -/
def Searched (prog : Prog) (S : List Key) (r : Bool × List Key) (p0 : Alt) (g : SRef) : Prop :=
  ∃ ex, r.2 = ex ++ S ∧ (∀ κ ∈ ex, κ ∈ prog.keys ∧ Key.live κ) ∧
    (r.1 = false → Covered r.2 p0 g ∧ ∀ κ ∈ ex, ClosedKey prog r.2 κ)

theorem edgeLoop_search (prog : Prog) (blk : Nat) (p : Alt) (g : SRef)
    (rec : List Key → Alt → SRef → Bool × List Key) (S0 : List Key)
    (hrec : ∀ (S : List Key) (k : Nat), k < (prog.edges blk).length →
      (∃ ex, S = ex ++ S0) → (∀ κ ∈ S, κ ∈ prog.keys ∧ Key.live κ) →
      Searched prog S (rec S (p.step prog blk k) (g.step prog blk k))
        (p.step prog blk k) (g.step prog blk k)) :
    ∀ (ks : List Nat), (∀ k ∈ ks, k < (prog.edges blk).length) → ∀ S : List Key,
      (∃ ex, S = ex ++ S0) → (∀ κ ∈ S, κ ∈ prog.keys ∧ Key.live κ) →
      ∃ ex, (edgeLoop rec prog blk p g ks S).2 = ex ++ S ∧
        (∀ κ ∈ ex, κ ∈ prog.keys ∧ Key.live κ) ∧
        ((edgeLoop rec prog blk p g ks S).1 = false →
          (∀ k ∈ ks, Covered (edgeLoop rec prog blk p g ks S).2
            (p.step prog blk k) (g.step prog blk k)) ∧
          ∀ κ ∈ ex, ClosedKey prog (edgeLoop rec prog blk p g ks S).2 κ)
  | [], _, S, _, _ => ⟨[], by simp [edgeLoop], by simp, fun _ => ⟨by simp, by simp⟩⟩
  | k :: ks, hks, S, hS, hl => by
    have hk : k < (prog.edges blk).length := hks k (by simp)
    obtain ⟨ex1, h2, hex1, hres⟩ := hrec S k hk hS hl
    by_cases hr : (rec S (p.step prog blk k) (g.step prog blk k)).1 = true
    · refine ⟨ex1, ?_, hex1, ?_⟩
      · simp [edgeLoop, hr, h2]
      · simp [edgeLoop, hr]
    · have hr' : (rec S (p.step prog blk k) (g.step prog blk k)).1 = false := by simpa using hr
      obtain ⟨hcov, hcl⟩ := hres hr'
      have hS' : ∃ ex, (rec S (p.step prog blk k) (g.step prog blk k)).2 = ex ++ S0 := by
        obtain ⟨e0, he0⟩ := hS
        exact ⟨ex1 ++ e0, by rw [h2, he0, List.append_assoc]⟩
      have hl' : ∀ κ ∈ (rec S (p.step prog blk k) (g.step prog blk k)).2,
          κ ∈ prog.keys ∧ Key.live κ := by
        intro κ hκ
        rw [h2] at hκ
        rcases List.mem_append.mp hκ with h | h
        · exact hex1 κ h
        · exact hl κ h
      obtain ⟨ex2, h3, hex2, hres2⟩ := edgeLoop_search prog blk p g rec S0 hrec ks
        (fun k' hk' => hks k' (by simp [hk'])) _ hS' hl'
      refine ⟨ex2 ++ ex1, ?_, ?_, ?_⟩
      · simp only [edgeLoop, hr, Bool.false_eq_true, ↓reduceIte]
        rw [h3, h2, List.append_assoc]
      · intro κ hκ
        rcases List.mem_append.mp hκ with h | h
        · exact hex2 κ h
        · exact hex1 κ h
      · intro hfalse
        simp only [edgeLoop, hr, Bool.false_eq_true, ↓reduceIte] at hfalse ⊢
        obtain ⟨hcov2, hcl2⟩ := hres2 hfalse
        have hsub : ∀ κ ∈ (rec S (p.step prog blk k) (g.step prog blk k)).2,
            κ ∈ (edgeLoop rec prog blk p g ks (rec S (p.step prog blk k) (g.step prog blk k)).2).2 := by
          intro κ hκ
          rw [h3]
          exact List.mem_append_right _ hκ
        refine ⟨?_, ?_⟩
        · intro k' hk'
          rcases List.mem_cons.mp hk' with rfl | hk'
          · exact hcov.mono hsub
          · exact hcov2 k' hk'
        · intro κ hκ
          rcases List.mem_append.mp hκ with h | h
          · exact hcl2 κ h
          · exact (hcl κ h).mono hsub

/-- **The search returns `false` only when no chain leaves what it
entered.** A call enters pairs that are new, and each is closed when the
call returns. The set `S` has pairs of the program, and there are fewer
pairs left than depth, so the depth is never used up. -/
theorem pairGo_search {prog : Prog} (hwf : prog.wf = true) :
    ∀ (f : Nat) (S : List Key) (p0 : Alt) (g : SRef) (c : Nat),
      Pos prog c p0 g → (∀ κ ∈ S, κ ∈ prog.keys ∧ Key.live κ) → prog.rem S < f →
      Searched prog S (pairGo prog f S p0 g) p0 g := by
  intro f
  induction f with
  | zero => intro S p0 g c _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro S p0 g c hpos hS hrem
    simp only [pairGo]
    rcases hs : p0.settle with ⟨p, nn⟩
    simp only
    cases nn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hposs : Pos prog c p g := hpos.settle hs
      have hcheck : p.check = .absent := settle_absent hs
      rw [prog.pairBlock_coh hposs.coh]
      cases hb : blockOf p g with
      | none =>
        refine ⟨[], by simp, by simp, fun hf => ⟨?_, by simp⟩⟩
        intro p' nn' hs'
        rw [hs] at hs'
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
        refine .inr (.inl ⟨hb, ?_⟩)
        simpa [Bool.and_eq_true] using hf
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ S
        · simp only [hk, ite_true]
          refine ⟨[], by simp, by simp, fun _ => ⟨?_, by simp⟩⟩
          intro p' nn' hs'
          rw [hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
          exact .inr (.inr ⟨blk, hb, hk⟩)
        · simp only [hk, ite_false]
          have hkey : ((p.ref, g, p.flag) : Key) ∈ prog.keys := hposs.mem_keys
          have hlive : Key.live (p.ref, g, p.flag) := by
            show blockOf p g ≠ none
            rw [hb]
            simp
          have hrem' : prog.rem (((p.ref, g, p.flag) : Key) :: S) < f := by
            have := Prog.rem_lt hkey hk
            omega
          have hS0 : ∀ κ ∈ ((p.ref, g, p.flag) : Key) :: S, κ ∈ prog.keys ∧ Key.live κ := by
            intro κ hκ
            rcases List.mem_cons.mp hκ with rfl | hκ
            · exact ⟨hkey, hlive⟩
            · exact hS κ hκ
          obtain ⟨ex, hex, hexl, hres⟩ := edgeLoop_search prog blk p g (pairGo prog f)
            (((p.ref, g, p.flag) : Key) :: S)
            (fun S' k hk' hext hl => by
              obtain ⟨ex', hex'⟩ := hext
              have hek : (prog.edges blk)[k]? = some (prog.edges blk)[k] :=
                List.getElem?_eq_getElem hk'
              obtain ⟨hpos', -⟩ := pos_step hwf hposs hb hek
              refine ih S' _ _ _ hpos' hl ?_
              have := Prog.rem_mono (prog := prog) (S := ((p.ref, g, p.flag) : Key) :: S)
                (S' := S') (by intro κ hκ; rw [hex']; exact List.mem_append_right _ hκ)
              omega)
            (List.range (prog.edges blk).length)
            (fun k hk' => List.mem_range.mp hk') (((p.ref, g, p.flag) : Key) :: S) ⟨[], by simp⟩ hS0
          refine ⟨ex ++ [((p.ref, g, p.flag) : Key)], ?_, ?_, ?_⟩
          · rw [hex]; simp
          · intro κ hκ
            rcases List.mem_append.mp hκ with h | h
            · exact hexl κ h
            · simp at h; subst h; exact ⟨hkey, hlive⟩
          · intro hf
            obtain ⟨hcov, hcl⟩ := hres hf
            have hmem : ((p.ref, g, p.flag) : Key) ∈
                (edgeLoop (pairGo prog f) prog blk p g (List.range (prog.edges blk).length)
                  (((p.ref, g, p.flag) : Key) :: S)).2 := by
              rw [hex]; simp
            have hsub : (∀ κ ∈ ex ++ [((p.ref, g, p.flag) : Key)] ++ S, κ ∈ _) := fun _ h => h
            refine ⟨?_, ?_⟩
            · intro p' nn' hs'
              rw [hs] at hs'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
              exact .inr (.inr ⟨blk, hb, hmem⟩)
            · intro κ hκ
              rcases List.mem_append.mp hκ with h | h
              · exact hcl κ h
              · simp at h
                subst h
                intro blk' hb' k hk'
                have hpe : (⟨p.ref, .absent, p.flag⟩ : Alt) = p := by
                  obtain ⟨r, c', f'⟩ := p
                  simp_all
                simp only [Key.alt, hpe] at hb' ⊢
                rw [hb] at hb'
                cases hb'
                exact hcov k (List.mem_range.mpr hk')
    · simp only [↓reduceIte]
      refine ⟨[], by simp, by simp, fun _ => ⟨?_, by simp⟩⟩
      intro p' nn' hs'
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
      exact .inl rfl

/-- A chain is found. A search that returned `false` left a closed set, and
a chain cannot leave it: the first pair of the chain is covered, and each
step reads a pair that its closed predecessor covers. -/
theorem pairGo_complete {prog : Prog} (hwf : prog.wf = true) {p0 : Alt} {g : SRef} {c : Nat}
    (hpos : Pos prog c p0 g) (h : Reaches prog p0 g) :
    (pairGo prog prog.fuel [] p0 g).1 = true := by
  cases hr : (pairGo prog prog.fuel [] p0 g).1 with
  | true => rfl
  | false => ?_
  have hf' := hr
  obtain ⟨ex, hex, -, hres⟩ := pairGo_search hwf prog.fuel [] p0 g c hpos (by simp) (by
    rw [Prog.rem_nil, Prog.keys_length]
    unfold Prog.fuel
    omega)
  obtain ⟨hcov, hcl⟩ := hres hf'
  have hclosed : ∀ q0 g', Reaches prog q0 g' → Covered (pairGo prog prog.fuel [] p0 g).2 q0 g' →
      False := by
    intro q0 g' hr
    induction hr with
    | done hs hb hb1 hb2 =>
      intro hc
      rcases hc _ _ hs with h | ⟨_, hn⟩ | ⟨blk, hb', _⟩
      · simp at h
      · exact hn ⟨hb1, hb2⟩
      · rw [hb] at hb'
        simp at hb'
    | @step p0' p' g' blk k hs hb hk _ ih =>
      intro hc
      rcases hc _ _ hs with h | ⟨hb', _⟩ | ⟨blk', hb', hm⟩
      · simp at h
      · rw [hb] at hb'
        simp at hb'
      · rw [hb] at hb'
        cases hb'
        apply ih
        have hmem : ((p'.ref, g', p'.flag) : Key) ∈ ex := by
          rw [hex] at hm
          simpa using hm
        have hpe : (⟨p'.ref, .absent, p'.flag⟩ : Alt) = p' := by
          have := settle_absent (a := p0') hs
          obtain ⟨r, c', f'⟩ := p'
          simp_all
        have := hcl _ hmem blk (by simp only [Key.alt, hpe]; exact hb) k hk
        simpa only [Key.alt, hpe] using this
  exact absurd (hclosed p0 g h hcov) id

/-- **Completeness.** A run that returns a nil pointer that the rule reports,
with the bad constant as the second result, is reported. The graph passes
`Prog.wf`, has loops and nests of any depth, and the run is as long as it
is. -/
theorem Prog.reports_complete {prog : Prog} (hwf : prog.wf = true) {path : List Visit}
    (h : prog.Returns path) : prog.reports = true := by
  obtain ⟨hv, hh, hr, hg⟩ := h
  have hf := prog.wf_facts hwf
  have hpos : Pos prog (here path) { ref := prog.retP, check := prog.retCheck, flag := false }
      prog.retS := by
    rw [hh]
    exact ⟨hf.retLt, hf.retP, hf.retS, hf.retCoh, hf.retDead⟩
  exact pairGo_complete hwf hpos (reaches_of_run hwf path _ _ hv hpos hr hg)

/-- **Exactly.** On a program that passes `Prog.wf`, the rule reports when
some run returns the pair, and only then. -/
theorem Prog.reports_iff {prog : Prog} (hwf : prog.wf = true) :
    prog.reports = true ↔ ∃ path, prog.Returns path :=
  ⟨fun h => Prog.reports_sound hwf h, fun ⟨_, h⟩ => Prog.reports_complete hwf h⟩

end Molint.Pairing
