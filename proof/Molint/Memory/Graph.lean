import Molint.Memory.Wf

/-!
# The graph: reachability, dominance, and how to build a run

`Prog.dominates` and `Prog.reaches` are breadth-first searches of a fixed
number of rounds. A proof that builds a run needs what they mean for walks:

* a block found by `reachFrom` has a walk to it (`Prog.reachFrom_reach`), and
  a block that a walk reaches without a block `z` is found in `Prog.n` rounds
  (`Prog.reachFrom_complete`), so that `Prog.dominates` says that every walk
  from the entry to a block passes through `z` (`Prog.dominates_iff`);
* the dominators of one block are in a chain (`Dom.chain`);
* after a run has reached `P`, the walk that a run to `c` took after its
  latest visit of `P` goes on from the run, and avoids `P` (and, where `G`
  dominates `P`, `G` too): `Prog.extend_avoid` and `Prog.extend_avoid2`.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## Walks, as lists of blocks -/

theorem Prog.step_index {prog : Prog} {b c : Nat} (h : prog.Step b c) :
    ∃ k : Nat, ∃ e : Edge, (prog.edges c)[k]? = some e ∧ e.pred = b := by
  obtain ⟨e, he, hb⟩ := h
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
  exact ⟨k, e, hk, hb⟩

theorem Prog.step_lt {prog : Prog} {b c : Nat} (h : prog.Step b c) : c < prog.n := by
  obtain ⟨e, he, _⟩ := h
  unfold Prog.edges at he
  cases hb : prog.blocks[c]? with
  | none => simp [hb] at he
  | some blk => exact (List.getElem?_eq_some_iff.mp hb).1

/-- A walk of the graph from the entry, as the list of blocks it visits, the
latest first, ending with the entry. -/
inductive Prog.Walk (prog : Prog) : Nat → List Nat → Prop where
  | start : Prog.Walk prog 0 [0]
  | step {b c : Nat} {ns : List Nat} : Prog.Walk prog b ns → prog.Step b c →
      Prog.Walk prog c (c :: ns)

/-- Every walk to `c` passes through `a`. -/
def Prog.Dom (prog : Prog) (a c : Nat) : Prop := ∀ ns, prog.Walk c ns → a ∈ ns

theorem Prog.Walk.head {prog : Prog} {c : Nat} {ns : List Nat} (h : prog.Walk c ns) :
    ∃ ns', ns = c :: ns' := by
  cases h with
  | start => exact ⟨[], rfl⟩
  | step _ _ => exact ⟨_, rfl⟩

/-- A run's walk. -/
def Prog.blocksOf (path : List Visit) : List Nat := path.map Visit.blk ++ [0]

theorem Prog.valid_walk {prog : Prog} : ∀ {path : List Visit}, Valid prog path →
    prog.Walk (here path) (Prog.blocksOf path)
  | [], _ => by simpa [here, Prog.blocksOf] using Prog.Walk.start
  | v :: rest, .cons hv ⟨e, he, hp⟩ => by
    have ih := Prog.valid_walk hv
    have hs : prog.Step (here rest) v.blk := ⟨e, List.mem_of_getElem? he, hp⟩
    simpa [here, Prog.blocksOf] using Prog.Walk.step ih hs

/-- A walk is the blocks of a run. -/
theorem Prog.walk_valid {prog : Prog} {c : Nat} {ns : List Nat} (h : prog.Walk c ns) :
    ∃ path, Valid prog path ∧ here path = c ∧ Prog.blocksOf path = ns := by
  induction h with
  | start => exact ⟨[], .nil, rfl, rfl⟩
  | @step b c ns _ hs ih =>
    obtain ⟨path, hv, hh, hb⟩ := ih
    obtain ⟨k, e, hk, hp⟩ := Prog.step_index hs
    refine ⟨⟨c, k⟩ :: path, .cons hv ⟨e, hk, hp.trans hh.symm⟩, rfl, ?_⟩
    simp [Prog.blocksOf] at hb ⊢
    exact hb

/-- Some run stands in any block that a walk reaches. -/
theorem Prog.valid_to {prog : Prog} {c : Nat} {ns : List Nat} (h : prog.Walk c ns) :
    ∃ path, Valid prog path ∧ here path = c :=
  let ⟨path, hv, hh, _⟩ := Prog.walk_valid h
  ⟨path, hv, hh⟩

theorem Prog.blocksOf_head (path : List Visit) : ∃ t, Prog.blocksOf path = here path :: t := by
  cases path with
  | nil => exact ⟨[], rfl⟩
  | cons v rest => exact ⟨_, rfl⟩

theorem Prog.blocksOf_ne_nil (path : List Visit) : Prog.blocksOf path ≠ [] := by
  obtain ⟨t, h⟩ := Prog.blocksOf_head path
  rw [h]; simp

/-- Visits that follow a walk from the block of a run extend that run. -/
theorem Prog.walk_extend {prog : Prog} :
    ∀ (X : List Nat) {c : Nat} {ns : List Nat}, prog.Walk c (X ++ ns) →
      ∀ {path : List Visit}, Valid prog path → Prog.blocksOf path = ns →
      ∃ ext : List Visit, Valid prog (ext ++ path) ∧ here (ext ++ path) = c ∧
        ext.map Visit.blk = X
  | [], c, ns, h, path, hv, hb => by
    refine ⟨[], hv, ?_, rfl⟩
    obtain ⟨ns', hns'⟩ := Prog.Walk.head h
    obtain ⟨t, ht⟩ := Prog.blocksOf_head path
    simp only [List.nil_append] at hns'
    rw [hb] at ht
    rw [hns'] at ht
    simp at ht
    simpa using ht.1.symm
  | x :: X, c, ns, h, path, hv, hb => by
    generalize hL : (x :: X) ++ ns = L at h
    cases h with
    | start =>
      exfalso
      simp only [List.cons_append, List.cons.injEq] at hL
      have : ns = [] := (List.append_eq_nil_iff.mp hL.2).2
      exact Prog.blocksOf_ne_nil path (hb.trans this)
    | @step b _ ns0 hw hs =>
      simp only [List.cons_append, List.cons.injEq] at hL
      obtain ⟨rfl, rfl⟩ := hL
      obtain ⟨ext, hv', hh, hm⟩ := Prog.walk_extend X hw hv hb
      obtain ⟨k, e, hk, hp⟩ := Prog.step_index hs
      refine ⟨⟨x, k⟩ :: ext, .cons hv' ⟨e, hk, hp.trans hh.symm⟩, rfl, ?_⟩
      simp [hm]

/-! ## The breadth-first search finds what a walk reaches -/

/-- A block that `reachFrom` finds has a walk to it, which avoids `avoid`. -/
theorem Prog.reachFrom_walk (prog : Prog) (avoid : Option Nat) :
    ∀ (f x : Nat), x ∈ prog.reachFrom avoid 0 f →
      ∃ ns, prog.Walk x ns ∧ ∀ z, avoid = some z → z ∉ ns := by
  intro f
  induction f with
  | zero =>
    intro x hx
    simp only [Prog.reachFrom] at hx
    split at hx
    · simp at hx
    · rename_i hne
      simp only [List.mem_singleton] at hx
      subst hx
      refine ⟨[0], .start, fun z hz => ?_⟩
      subst hz
      simpa using hne
  | succ f ih =>
    intro x hx
    simp only [Prog.reachFrom, Prog.grow, List.mem_append, List.mem_filter] at hx
    rcases hx with hx | ⟨_, hx⟩
    · exact ih x hx
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem] at hx
      obtain ⟨⟨_, hav⟩, e, he, hpred⟩ := hx
      obtain ⟨ns, hw, hn⟩ := ih _ hpred
      refine ⟨x :: ns, .step hw ⟨e, he, rfl⟩, fun z hz => ?_⟩
      subst hz
      simp only [List.mem_cons, not_or]
      exact ⟨fun h => hav (by rw [h]), hn z rfl⟩

theorem Prog.reachFrom_mono (prog : Prog) (avoid : Option Nat) (a : Nat) :
    ∀ f, prog.reachFrom avoid a f ⊆ prog.reachFrom avoid a (f + 1) := by
  intro f x hx
  simp only [Prog.reachFrom, Prog.grow]
  exact List.mem_append_left _ hx

theorem Prog.reachFrom_mono' (prog : Prog) (avoid : Option Nat) (a : Nat) :
    ∀ f g, f ≤ g → prog.reachFrom avoid a f ⊆ prog.reachFrom avoid a g := by
  intro f g hfg
  induction hfg with
  | refl => exact fun _ h => h
  | step _ ih => exact fun x hx => Prog.reachFrom_mono prog avoid a _ (ih hx)

/-- The blocks found are distinct, and blocks of the graph. -/
theorem Prog.reachFrom_nodup (prog : Prog) (avoid : Option Nat) (a : Nat) (hn : a < prog.n) :
    ∀ f, (prog.reachFrom avoid a f).Nodup ∧ ∀ x ∈ prog.reachFrom avoid a f, x < prog.n := by
  intro f
  induction f with
  | zero =>
    simp only [Prog.reachFrom]
    split
    · simp
    · simp [hn]
  | succ f ih =>
    obtain ⟨hnd, hlt⟩ := ih
    simp only [Prog.reachFrom, Prog.grow]
    refine ⟨?_, ?_⟩
    · rw [List.nodup_append]
      refine ⟨hnd, ?_, ?_⟩
      · exact (List.nodup_range).filter _
      · intro x hx y hy hxy
        subst hxy
        simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hy
        exact hy.2.1.1 hx
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hlt x hx
      · exact List.mem_range.mp (List.mem_filter.mp hx).1

/-- The blocks that have an edge from the blocks found are found. -/
def Prog.Closed (prog : Prog) (avoid : Option Nat) (S : List Nat) : Prop :=
  ∀ c, c < prog.n → avoid ≠ some c → (∃ e ∈ prog.edges c, e.pred ∈ S) → c ∈ S

theorem Prog.grow_closed (prog : Prog) (avoid : Option Nat) {S : List Nat}
    (h : prog.Closed avoid S) : prog.grow avoid S = S := by
  unfold Prog.grow
  have : (List.range prog.n).filter (fun c =>
      decide (c ∉ S) && decide (avoid ≠ some c) && (prog.edges c).any fun e => S.contains e.pred) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro c hc
    simp only [List.mem_range] at hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.contains_iff_mem, not_and]
    intro hnot hav
    exact hnot.1 (h c hc hnot.2 hav)
  rw [this, List.append_nil]

theorem Prog.grow_longer (prog : Prog) (avoid : Option Nat) {S : List Nat}
    (h : ¬ prog.Closed avoid S) : S.length < (prog.grow avoid S).length := by
  simp only [Prog.Closed, Classical.not_forall] at h
  obtain ⟨c, hc, hav, ⟨e, he, hp⟩, hnot⟩ := h
  unfold Prog.grow
  rw [List.length_append]
  have : 0 < ((List.range prog.n).filter (fun c =>
      decide (c ∉ S) && decide (avoid ≠ some c) && (prog.edges c).any fun e => S.contains e.pred)).length := by
    apply List.length_pos_of_mem (a := c)
    simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
      List.contains_iff_mem]
    exact ⟨hc, ⟨hnot, hav⟩, e, he, hp⟩
  omega

theorem Prog.closed_nil (prog : Prog) (avoid : Option Nat) : prog.Closed avoid [] := by
  intro c _ _ ⟨e, _, hp⟩
  simp at hp

/-- After `Prog.n` rounds, the search has found everything it can. -/
theorem Prog.reachFrom_closed (prog : Prog) (avoid : Option Nat) (a : Nat) (hn : a < prog.n) :
    prog.Closed avoid (prog.reachFrom avoid a prog.n) := by
  have key : ∀ f, ¬ prog.Closed avoid (prog.reachFrom avoid a f) → f + 1 ≤ (prog.reachFrom avoid a f).length := by
    intro f
    induction f with
    | zero =>
      intro h
      cases hl : prog.reachFrom avoid a 0 with
      | nil =>
        rw [hl] at h
        exact absurd (prog.closed_nil avoid) h
      | cons x xs => simp
    | succ f ih =>
      intro h
      have hf : ¬ prog.Closed avoid (prog.reachFrom avoid a f) := by
        intro hc
        apply h
        have : prog.reachFrom avoid a (f + 1) = prog.reachFrom avoid a f := prog.grow_closed avoid hc
        rw [this]
        exact hc
      have h1 := ih hf
      have h2 := prog.grow_longer avoid hf
      have : prog.reachFrom avoid a (f + 1) = prog.grow avoid (prog.reachFrom avoid a f) := rfl
      rw [this]
      omega
  refine Classical.byContradiction fun h => ?_
  have h1 := key prog.n h
  obtain ⟨hnd, hlt⟩ := Prog.reachFrom_nodup prog avoid a hn prog.n
  have hsub : prog.reachFrom avoid a prog.n ⊆ List.range prog.n := fun x hx => List.mem_range.mpr (hlt x hx)
  have := hnd.length_le_of_subset hsub
  simp at this
  omega

/-- **A walk that avoids `z` is found, in `Prog.n` rounds.** -/
theorem Prog.reachFrom_complete (prog : Prog) (hn : 0 < prog.n) {z : Nat} :
    ∀ {x : Nat} {ns : List Nat}, prog.Walk x ns → z ∉ ns →
      x ∈ prog.reachFrom (some z) 0 prog.n := by
  intro x ns hw
  induction hw with
  | start =>
    intro hz
    have h0 : (0 : Nat) ∈ prog.reachFrom (some z) 0 0 := by
      simp only [Prog.reachFrom]
      have : ¬ (some z = some 0) := fun h => hz (by simp at h; simp [h])
      simp [this]
    exact Prog.reachFrom_mono' prog _ 0 0 prog.n (Nat.zero_le _) h0
  | @step b c ns hw hs ih =>
    intro hz
    simp only [List.mem_cons, not_or] at hz
    have hb := ih hz.2
    obtain ⟨e, he, hp⟩ := hs
    exact Prog.reachFrom_closed prog (some z) 0 hn c (Prog.step_lt ⟨e, he, hp⟩)
      (fun h => hz.1 (by simp at h; exact h)) ⟨e, he, by rw [hp]; exact hb⟩

/-- A block that a walk from `a` reaches is found by `Prog.reaches`. -/
theorem Prog.reaches_of_reach (prog : Prog) {a b : Nat} (ha : a < prog.n) (h : prog.Reach a b) :
    prog.reaches a b = true := by
  unfold Prog.reaches
  rw [List.contains_iff_mem]
  induction h with
  | refl =>
    apply Prog.reachFrom_mono' prog none _ 0 prog.n (Nat.zero_le _)
    simp [Prog.reachFrom]
  | @tail x y _ hs ih =>
    obtain ⟨e, he, hp⟩ := hs
    exact Prog.reachFrom_closed prog none a ha y (Prog.step_lt ⟨e, he, hp⟩) (by simp)
      ⟨e, he, by rw [hp]; exact ih⟩

/-- `Prog.dominates` says that every walk to the block passes the dominator. -/
theorem contains_false_iff {l : List Nat} {x : Nat} : l.contains x = false ↔ x ∉ l := by
  rw [Bool.eq_false_iff, Ne, List.contains_iff_mem]

theorem Prog.dominates_iff (prog : Prog) (hn : 0 < prog.n) (a c : Nat) :
    prog.dominates a c = true ↔ prog.Dom a c := by
  unfold Prog.dominates
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', contains_false_iff]
  constructor
  · rintro (rfl | h) ns hw
    · obtain ⟨ns', rfl⟩ := Prog.Walk.head hw
      simp
    · refine Classical.byContradiction fun hna => ?_
      exact h (Prog.reachFrom_complete prog hn hw hna)
  · intro h
    by_cases hac : a = c
    · exact .inl hac
    · right
      intro hmem
      obtain ⟨ns, hw, hn'⟩ := Prog.reachFrom_walk prog (some a) _ c hmem
      exact hn' a rfl (h ns hw)

/-! ## Dominance of walks -/

theorem list_first {l : List Nat} {x : Nat} (h : x ∈ l) : ∃ X Y, l = X ++ x :: Y ∧ x ∉ X := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hxy : x = y
    · subst hxy
      exact ⟨[], l, rfl, by simp⟩
    · have hl : x ∈ l := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h hxy
        · exact h
      obtain ⟨X, Y, rfl, hX⟩ := ih hl
      exact ⟨y :: X, Y, rfl, by simp [hxy, hX]⟩

theorem list_last {l : List Nat} {x : Nat} (h : x ∈ l) : ∃ X Y, l = X ++ x :: Y ∧ x ∉ Y := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hx : x ∈ l
    · obtain ⟨X, Y, rfl, hY⟩ := ih hx
      exact ⟨y :: X, Y, rfl, hY⟩
    · have hxy : x = y := by
        rcases List.mem_cons.mp h with h | h
        · exact h
        · exact absurd h hx
      subst hxy
      exact ⟨[], l, rfl, hx⟩

theorem list_first_unique {x : Nat} : ∀ {X X' Y Y' : List Nat},
    X ++ x :: Y = X' ++ x :: Y' → x ∉ X → x ∉ X' → X = X'
  | [], [], _, _, _, _, _ => rfl
  | [], x' :: X', _, _, h, _, hx' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by simp [h.1]) hx'
  | y :: X, [], _, _, h, hx, _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by simp [h.1]) hx
  | y :: X, y' :: X', _, _, h, hx, hx' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have := list_first_unique h (fun m => hx (List.mem_cons_of_mem _ m)) (fun m => hx' (List.mem_cons_of_mem _ m))
    rw [this]

/-- The part of a walk up to a block is a walk. -/
theorem Prog.Walk.prefix_walk {prog : Prog} {c : Nat} {ns : List Nat} (h : prog.Walk c ns) :
    ∀ (X : List Nat) (b : Nat) (Y : List Nat), ns = X ++ b :: Y → prog.Walk b (b :: Y) := by
  induction h with
  | start =>
    intro X b Y hX
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      exact .start
    | cons x X' => simp at hX
  | @step b' c' ns' hw hs ih =>
    intro X b Y hX
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      exact .step hw hs
    | cons x X' =>
      simp only [List.cons_append, List.cons.injEq] at hX
      exact ih X' b Y hX.2

/-- A walk that goes through `b` goes on from `b` as any walk to `b` does. -/
theorem Prog.Walk.replace {prog : Prog} {c : Nat} {ns : List Nat} (h : prog.Walk c ns) :
    ∀ (X : List Nat) (b : Nat) (Y Z : List Nat), ns = X ++ b :: Y → prog.Walk b (b :: Z) →
      prog.Walk c (X ++ b :: Z) := by
  induction h with
  | start =>
    intro X b Y Z hX hZ
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      simpa using hZ
    | cons x X' => simp at hX
  | @step b' c' ns' hw hs ih =>
    intro X b Y Z hX hZ
    cases X with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hX
      obtain ⟨rfl, rfl⟩ := hX
      simpa using hZ
    | cons x X' =>
      simp only [List.cons_append, List.cons.injEq] at hX
      obtain ⟨rfl, hX⟩ := hX
      exact .step (ih X' b Y Z hX hZ) hs

theorem Prog.Dom.trans {prog : Prog} {a b c : Nat} (hab : prog.Dom a b) (hbc : prog.Dom b c) :
    prog.Dom a c := by
  intro ns hw
  obtain ⟨X, Y, hX, _⟩ := list_first (hbc ns hw)
  have := hab _ (hw.prefix_walk X b Y hX)
  rw [hX]
  exact List.mem_append_right _ this

/-- The dominators of a block are in a chain. -/
theorem Prog.Dom.chain {prog : Prog} {a b c : Nat} (ha : prog.Dom a c) (hb : prog.Dom b c)
    {ns : List Nat} (hw : prog.Walk c ns) : prog.Dom a b ∨ prog.Dom b a := by
  refine Classical.byContradiction fun h => ?_
  simp only [not_or] at h
  obtain ⟨hnab, hnba⟩ := h
  simp only [Prog.Dom, Classical.not_forall] at hnab hnba
  obtain ⟨U, hU, haU⟩ := hnab
  obtain ⟨V, hV, hbV⟩ := hnba
  obtain ⟨Xb, Zb, hXb, hbXb⟩ := list_first (hb ns hw)
  obtain ⟨Xa, Za, hXa, haXa⟩ := list_first (ha ns hw)
  obtain ⟨U', rfl⟩ := hU.head
  obtain ⟨V', rfl⟩ := hV.head
  have h1 := ha _ (hw.replace Xb b Zb U' hXb hU)
  have h2 := hb _ (hw.replace Xa a Za V' hXa hV)
  have haXb : a ∈ Xb := by
    simp only [List.mem_append, List.mem_cons] at h1
    rcases h1 with h1 | h1 | h1
    · exact h1
    · exact absurd (by simp [h1]) haU
    · exact absurd (by simp [h1]) haU
  have hbXa : b ∈ Xa := by
    simp only [List.mem_append, List.mem_cons] at h2
    rcases h2 with h2 | h2 | h2
    · exact h2
    · exact absurd (by simp [h2]) hbV
    · exact absurd (by simp [h2]) hbV
  obtain ⟨X1, X2, hX1, haX1⟩ := list_first haXb
  have hns : ns = X1 ++ a :: (X2 ++ b :: Zb) := by rw [hXb, hX1]; simp
  have := list_first_unique (hXa.symm.trans hns) haXa haX1
  rw [this] at hbXa
  exact hbXb (by rw [hX1]; exact List.mem_append_left _ hbXa)

/-- **Two dominators, the earlier one and the later one.** A walk to `c` that
passes the later dominator `P` goes on from it to `c` without visiting `P`
or the earlier dominator `G` again. -/
theorem Prog.Dom.avoid2 {prog : Prog} {G P c : Nat} (hGP : prog.Dom G P) (hPc : prog.Dom P c)
    (hne : G ≠ P) {ns : List Nat} (hw : prog.Walk c ns) {nsP : List Nat} (hP : prog.Walk P nsP) :
    ∃ X, prog.Walk c (X ++ nsP) ∧ G ∉ X ∧ P ∉ X := by
  obtain ⟨Z, rfl⟩ := hP.head
  have hGc : prog.Dom G c := hGP.trans hPc
  obtain ⟨X0, Y0, hX0, hGX0⟩ := list_first (hGc ns hw)
  by_cases hPX0 : P ∈ X0
  · obtain ⟨X, X1, hX, hPX⟩ := list_first hPX0
    refine ⟨X, ?_, fun m => hGX0 (by rw [hX]; exact List.mem_append_left _ m), hPX⟩
    have : ns = X ++ P :: (X1 ++ G :: Y0) := by rw [hX0, hX]; simp
    exact hw.replace X P _ Z this hP
  · exfalso
    obtain ⟨A, B, hAB, hGB⟩ := list_last (hGc ns hw)
    have hwG : prog.Walk G (G :: B) := hw.prefix_walk A G B hAB
    have hPB : P ∉ B := by
      intro hPB
      obtain ⟨B1, B2, hB, _⟩ := list_first hPB
      have hwP : prog.Walk P (P :: B2) :=
        hw.prefix_walk (A ++ G :: B1) P B2 (by rw [hAB, hB]; simp)
      have := hGP _ hwP
      simp only [List.mem_cons] at this
      rcases this with h | h
      · exact hne h
      · exact hGB (by rw [hB]; exact List.mem_append_right _ (List.mem_cons_of_mem _ h))
    have hwc : prog.Walk c (X0 ++ G :: B) := hw.replace X0 G Y0 B hX0 hwG
    have := hPc _ hwc
    simp only [List.mem_append, List.mem_cons] at this
    rcases this with h | h | h
    · exact hPX0 h
    · exact hne h.symm
    · exact hPB h

/-- A run that stands in `P` goes on to any block `c` that `P` dominates, by the
walk that some run to `c` takes after its latest visit of `P`. -/
theorem Prog.extend_avoid {prog : Prog} {P c : Nat} (hPc : prog.Dom P c)
    {ns : List Nat} (hw : prog.Walk c ns) {path : List Visit} (hv : Valid prog path)
    (hh : here path = P) :
    ∃ ext : List Visit, Valid prog (ext ++ path) ∧ here (ext ++ path) = c ∧
      ∀ w ∈ ext, w.blk ≠ P := by
  obtain ⟨X, Y, hX, hPX⟩ := list_first (hPc ns hw)
  obtain ⟨t, ht⟩ := Prog.blocksOf_head path
  rw [hh] at ht
  have hw' : prog.Walk c (X ++ Prog.blocksOf path) := by
    rw [ht]; exact hw.replace X P Y t hX (by rw [← ht, ← hh]; exact Prog.valid_walk hv)
  obtain ⟨ext, hv', hh', hm⟩ := Prog.walk_extend X hw' hv rfl
  refine ⟨ext, hv', hh', fun w hw'' hb => hPX ?_⟩
  rw [← hm]
  exact List.mem_map.mpr ⟨w, hw'', hb⟩

/-- As `Prog.extend_avoid`, and the walk does not visit `G`, which dominates `P`, either. -/
theorem Prog.extend_avoid2 {prog : Prog} {G P c : Nat} (hGP : prog.Dom G P) (hPc : prog.Dom P c)
    (hne : G ≠ P) {ns : List Nat} (hw : prog.Walk c ns) {path : List Visit} (hv : Valid prog path)
    (hh : here path = P) :
    ∃ ext : List Visit, Valid prog (ext ++ path) ∧ here (ext ++ path) = c ∧
      ∀ w ∈ ext, w.blk ≠ P ∧ w.blk ≠ G := by
  have hwP : prog.Walk P (Prog.blocksOf path) := by
    have := Prog.valid_walk hv
    rwa [hh] at this
  obtain ⟨X, hwc, hG, hP⟩ := Prog.Dom.avoid2 hGP hPc hne hw hwP
  obtain ⟨ext, hv', hh', hm⟩ := Prog.walk_extend X hwc hv rfl
  refine ⟨ext, hv', hh', fun w hw'' => ⟨fun hb => hP ?_, fun hb => hG ?_⟩⟩
  · rw [← hm]; exact List.mem_map.mpr ⟨w, hw'', hb⟩
  · rw [← hm]; exact List.mem_map.mpr ⟨w, hw'', hb⟩

end Molint.Memory
