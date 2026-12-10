import Molint.LocalStore.Rule

/-!
# The walk finds the stores that reach the load, and no others

`storesReaching` walks back from the load and keeps a `seen` set of blocks, so
that a loop ends. A search with a `seen` set finds everything that exists only
when every block it skips was, or will be, searched in full. This file proves
that for `Prog.storesWalk`, with no hypothesis beyond the graph being one
(every edge comes from a block), so that `Prog.storesWalk_complete` and
`Prog.storesWalk_sound` hold of any program of the model.

`Prog.Reaches b e d` says what "reaches" means, without a `seen` set and
without fuel: the store `d` is the last store before event `e` of block `b`,
or `b` has no such store and some predecessor `p` has `d` as a store that
reaches the end of `p`.

| Theorem | Says |
| --- | --- |
| `Prog.storesWalk_sound` | what the walk returns reaches |
| `Prog.storesWalk_complete` | every store that reaches is returned, whatever it skipped |
| `Prog.mem_storesReaching` | the two together, for `storesReaching` |
-/

namespace Molint.LocalStore

/-- The store `d` reaches event `e` of block `b`: no store comes between them
on some path back from there. -/
inductive Prog.Reaches (prog : Prog) : Nat → Nat → Pos → Prop where
  | here {b e i : Nat} : prog.lastStore b e = some i → prog.Reaches b e ⟨b, i⟩
  | back {b e p : Nat} {d : Pos} : prog.lastStore b e = none → p ∈ prog.preds b →
      prog.Reaches p (prog.len p) d → prog.Reaches b e d

/-! ## What the descending scan finds -/

theorem Prog.lastStore_some (prog : Prog) (b : Nat) :
    ∀ {e i : Nat}, prog.lastStore b e = some i →
      i < e ∧ (∃ ev, prog.eventAt b i = some ev ∧ ev.stores = true) ∧
        ∀ j, i < j → j < e → ∀ ev, prog.eventAt b j = some ev → ev.stores = false
  | 0, i, h => by simp [Prog.lastStore] at h
  | e + 1, i, h => by
    unfold Prog.lastStore at h
    cases hev : prog.eventAt b e with
    | none =>
      rw [hev] at h
      simp only at h
      obtain ⟨h1, h2, h3⟩ := Prog.lastStore_some prog b h
      refine ⟨by omega, h2, fun j hij hje ev hj => ?_⟩
      by_cases hje' : j < e
      · exact h3 j hij hje' ev hj
      · have : j = e := by omega
        subst this
        simp [hev] at hj
    | some ev =>
      rw [hev] at h
      simp only at h
      by_cases hs : ev.stores = true
      · simp only [hs, ite_true, Option.some.injEq] at h
        subst h
        exact ⟨by omega, ⟨ev, hev, hs⟩, fun j hij hje => by omega⟩
      · simp only [hs] at h
        obtain ⟨h1, h2, h3⟩ := Prog.lastStore_some prog b h
        refine ⟨by omega, h2, fun j hij hje ev' hj => ?_⟩
        by_cases hje' : j < e
        · exact h3 j hij hje' ev' hj
        · have : j = e := by omega
          subst this
          rw [hev] at hj
          cases hj
          simpa using hs

theorem Prog.lastStore_none (prog : Prog) (b : Nat) :
    ∀ {e : Nat}, prog.lastStore b e = none →
      ∀ j, j < e → ∀ ev, prog.eventAt b j = some ev → ev.stores = false
  | 0, _, j, hj, _, _ => by omega
  | e + 1, h, j, hj, ev, hev => by
    unfold Prog.lastStore at h
    by_cases hje : j < e
    · cases hev' : prog.eventAt b e with
      | none =>
        rw [hev'] at h
        exact Prog.lastStore_none prog b h j hje ev hev
      | some ev' =>
        rw [hev'] at h
        simp only at h
        by_cases hs : ev'.stores = true
        · simp [hs] at h
        · simp only [hs] at h
          exact Prog.lastStore_none prog b h j hje ev hev
    · have : j = e := by omega
      subst this
      cases hev' : prog.eventAt b j with
      | none => simp [hev'] at hev
      | some ev' =>
        rw [hev'] at h
        simp only at h
        rw [hev'] at hev
        cases hev
        by_cases hs : ev.stores = true
        · simp [hs] at h
        · simpa using hs

theorem Prog.lastStore_pos (prog : Prog) (b : Nat) :
    ∀ {e i : Nat}, prog.lastStore b e = some i → ∃ ev, prog.eventAt b i = some ev ∧ ev.stores = true :=
  fun h => (Prog.lastStore_some prog b h).2.1

/-! ## What the walk returns reaches -/

/-- One step of the loop over predecessors in `storesWalk`. -/
def Prog.walkStep (prog : Prog) (f : Nat) (acc : List Nat × List Pos) (p : Nat) :
    List Nat × List Pos :=
  if p ∈ acc.1 then acc else prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2

theorem Prog.storesWalk_succ (prog : Prog) (f b e : Nat) (seen : List Nat) (out : List Pos) :
    prog.storesWalk (f + 1) b e seen out =
      match prog.lastStore b e with
      | some i => (seen, out ++ [⟨b, i⟩])
      | none => (prog.preds b).foldl (prog.walkStep f) (seen, out) := rfl

theorem Prog.walkLoop_sound (prog : Prog) (f : Nat)
    (ih : ∀ b e seen out d, d ∈ (prog.storesWalk f b e seen out).2 → d ∈ out ∨ prog.Reaches b e d) :
    ∀ (ps : List Nat) (acc : List Nat × List Pos) (d : Pos),
      d ∈ (ps.foldl (prog.walkStep f) acc).2 → d ∈ acc.2 ∨ ∃ p ∈ ps, prog.Reaches p (prog.len p) d
  | [], acc, d, h => Or.inl h
  | p :: ps, acc, d, h => by
    simp only [List.foldl_cons] at h
    rcases Prog.walkLoop_sound prog f ih ps _ d h with h | ⟨q, hq, hr⟩
    · unfold Prog.walkStep at h
      by_cases hp : p ∈ acc.1
      · simp only [hp, ite_true] at h; exact Or.inl h
      · simp only [hp] at h
        rcases ih p (prog.len p) (p :: acc.1) acc.2 d h with h | h
        · exact Or.inl h
        · exact Or.inr ⟨p, by simp, h⟩
    · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hr⟩

/-- **What the walk returns reaches the load.** -/
theorem Prog.storesWalk_sound (prog : Prog) :
    ∀ (f b e : Nat) (seen : List Nat) (out : List Pos) (d : Pos),
      d ∈ (prog.storesWalk f b e seen out).2 → d ∈ out ∨ prog.Reaches b e d
  | 0, _, _, _, _, d, h => Or.inl h
  | f + 1, b, e, seen, out, d, h => by
    rw [Prog.storesWalk_succ] at h
    cases hl : prog.lastStore b e with
    | some i =>
      rw [hl] at h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with h | h
      · exact Or.inl h
      · subst h; exact Or.inr (.here hl)
    | none =>
      rw [hl] at h
      rcases Prog.walkLoop_sound prog f (Prog.storesWalk_sound prog f) (prog.preds b) (seen, out) d h
        with h | ⟨p, hp, hr⟩
      · exact Or.inl h
      · exact Or.inr (.back hl hp hr)

/-! ## What exists is found -/

/-- A block is closed in a state of the walk when its last store is in `out`,
or, when it has none, all its predecessors are in `seen`, so that the walk has
entered them. -/
def Prog.Closed (prog : Prog) (seen : List Nat) (out : List Pos) (p : Nat) : Prop :=
  (∀ i, prog.lastStore p (prog.len p) = some i → (⟨p, i⟩ : Pos) ∈ out) ∧
  (prog.lastStore p (prog.len p) = none → ∀ q ∈ prog.preds p, q ∈ seen)

theorem Prog.Closed.mono {prog : Prog} {seen seen' : List Nat} {out out' : List Pos} {p : Nat}
    (h : prog.Closed seen out p) (hs : seen ⊆ seen') (ho : out ⊆ out') :
    prog.Closed seen' out' p :=
  ⟨fun i hi => ho (h.1 i hi), fun hn q hq => hs (h.2 hn q hq)⟩

/-- What a call of the walk leaves behind. `seen` grows without repeats and
stays inside the blocks, `out` grows, the call has found the last store of
its own block or entered every predecessor, and every block it entered is
closed. -/
def Prog.WalkSpec (prog : Prog) (f : Nat) : Prop :=
  ∀ (b e : Nat) (seen : List Nat) (out : List Pos),
    seen.Nodup → (∀ x ∈ seen, x < prog.n) → prog.n + 1 ≤ f + seen.length →
    seen ⊆ (prog.storesWalk f b e seen out).1
    ∧ (prog.storesWalk f b e seen out).1.Nodup
    ∧ (∀ x ∈ (prog.storesWalk f b e seen out).1, x < prog.n)
    ∧ out ⊆ (prog.storesWalk f b e seen out).2
    ∧ (∀ i, prog.lastStore b e = some i → (⟨b, i⟩ : Pos) ∈ (prog.storesWalk f b e seen out).2)
    ∧ (prog.lastStore b e = none → ∀ q ∈ prog.preds b, q ∈ (prog.storesWalk f b e seen out).1)
    ∧ (∀ p ∈ (prog.storesWalk f b e seen out).1, p ∉ seen →
        prog.Closed (prog.storesWalk f b e seen out).1 (prog.storesWalk f b e seen out).2 p)

theorem Prog.walkLoop_spec (prog : Prog) (f : Nat) (ih : prog.WalkSpec f) :
    ∀ (ps : List Nat) (acc : List Nat × List Pos),
      (∀ q ∈ ps, q < prog.n) → acc.1.Nodup → (∀ x ∈ acc.1, x < prog.n) →
      prog.n ≤ f + acc.1.length →
      acc.1 ⊆ (ps.foldl (prog.walkStep f) acc).1
      ∧ (ps.foldl (prog.walkStep f) acc).1.Nodup
      ∧ (∀ x ∈ (ps.foldl (prog.walkStep f) acc).1, x < prog.n)
      ∧ acc.2 ⊆ (ps.foldl (prog.walkStep f) acc).2
      ∧ (∀ q ∈ ps, q ∈ (ps.foldl (prog.walkStep f) acc).1)
      ∧ (∀ p ∈ (ps.foldl (prog.walkStep f) acc).1, p ∉ acc.1 →
          prog.Closed (ps.foldl (prog.walkStep f) acc).1 (ps.foldl (prog.walkStep f) acc).2 p)
  | [], acc, _, hnd, hlt, _ => by
    simp only [List.foldl_nil]
    exact ⟨fun x hx => hx, hnd, hlt, fun x hx => hx, by simp, fun p hp hn => absurd hp hn⟩
  | p :: ps, acc, hps, hnd, hlt, hfuel => by
    simp only [List.foldl_cons]
    have hpn : p < prog.n := hps p (by simp)
    have hps' : ∀ q ∈ ps, q < prog.n := fun q hq => hps q (by simp [hq])
    by_cases hp : p ∈ acc.1
    · have hstep : prog.walkStep f acc p = acc := by simp [Prog.walkStep, hp]
      rw [hstep]
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Prog.walkLoop_spec prog f ih ps acc hps' hnd hlt hfuel
      refine ⟨h1, h2, h3, h4, ?_, h6⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact h1 hp
      · exact h5 q hq
    · have hstep : prog.walkStep f acc p
          = prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2 := by
        simp [Prog.walkStep, hp]
      rw [hstep]
      have hnd' : (p :: acc.1).Nodup := List.nodup_cons.mpr ⟨hp, hnd⟩
      have hlt' : ∀ x ∈ p :: acc.1, x < prog.n := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hpn
        · exact hlt x hx
      have hfuel' : prog.n + 1 ≤ f + (p :: acc.1).length := by
        simp only [List.length_cons]; omega
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ :=
        ih p (prog.len p) (p :: acc.1) acc.2 hnd' hlt' hfuel'
      have hlen : (p :: acc.1).length ≤ (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).1.length :=
        List.Nodup.length_le_of_subset hnd' c1
      simp only [List.length_cons] at hlen
      obtain ⟨d1, d2, d3, d4, d5, d6⟩ := Prog.walkLoop_spec prog f ih ps
        (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2) hps' c2 c3 (by omega)
      have hcl : prog.Closed (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).1
          (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).2 p :=
        ⟨c5, c6⟩
      refine ⟨fun x hx => d1 (c1 (List.mem_cons_of_mem _ hx)), d2, d3,
        fun x hx => d4 (c4 hx), ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact d1 (c1 (by simp))
        · exact d5 q hq
      · intro x hx hxn
        by_cases hxc : x ∈ (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).1
        · have hcx : prog.Closed (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).1
              (prog.storesWalk f p (prog.len p) (p :: acc.1) acc.2).2 x := by
            by_cases hxp : x = p
            · subst hxp; exact hcl
            · exact c7 x hxc (by simp [hxp, hxn])
          exact hcx.mono d1 d4
        · exact d6 x hx hxc

theorem Prog.storesWalk_spec (prog : Prog) (hg : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) :
    ∀ f, prog.WalkSpec f
  | 0 => by
    intro b e seen out hnd hlt hfuel
    have := List.Nodup.length_le_of_subset hnd (l₂ := List.range prog.n)
      (fun x hx => List.mem_range.mpr (hlt x hx))
    simp only [List.length_range] at this
    omega
  | f + 1 => by
    intro b e seen out hnd hlt hfuel
    rw [Prog.storesWalk_succ]
    cases hl : prog.lastStore b e with
    | some i =>
      simp only
      refine ⟨fun x hx => hx, hnd, hlt, fun x hx => by simp [hx], ?_, by simp, ?_⟩
      · intro j hj; cases hj; simp
      · intro p hp hn; exact absurd hp hn
    | none =>
      simp only
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Prog.walkLoop_spec prog f (Prog.storesWalk_spec prog hg f)
        (prog.preds b) (seen, out) (hg b) hnd hlt (by simp only; omega)
      exact ⟨h1, h2, h3, h4, by simp, fun _ => h5, h6⟩

/-- A block that the walk entered, and the stores that reach its end, are in
what the walk returned. -/
theorem Prog.reaches_of_entered (prog : Prog) {seen : List Nat} {out : List Pos}
    (hc : ∀ p ∈ seen, prog.Closed seen out p) :
    ∀ {b e : Nat} {d : Pos}, prog.Reaches b e d → e = prog.len b → b ∈ seen → d ∈ out
  | _, _, _, .here h, he, hb => by
    subst he
    exact (hc _ hb).1 _ h
  | _, _, _, .back hn hp hr, he, hb => by
    subst he
    exact Prog.reaches_of_entered prog hc hr rfl ((hc _ hb).2 hn _ hp)

/-- **Every store that reaches the load is returned**, whatever the `seen` set
skipped. -/
theorem Prog.storesWalk_complete (prog : Prog) (hg : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    {d : Pos} (h : prog.Reaches prog.ret prog.pos d) : d ∈ prog.storesReaching := by
  obtain ⟨-, c2, c3, -, c5, c6, c7⟩ :=
    Prog.storesWalk_spec prog hg (prog.n + 1) prog.ret prog.pos [] []
      List.nodup_nil (by simp) (by simp)
  unfold Prog.storesReaching
  have hc : ∀ p ∈ (prog.storesWalk (prog.n + 1) prog.ret prog.pos [] []).1,
      prog.Closed (prog.storesWalk (prog.n + 1) prog.ret prog.pos [] []).1
        (prog.storesWalk (prog.n + 1) prog.ret prog.pos [] []).2 p :=
    fun p hp => c7 p hp (by simp)
  cases h with
  | here hl => exact c5 _ hl
  | back hn hp hr => exact Prog.reaches_of_entered prog hc hr rfl (c6 hn _ hp)

/-- **The walk finds the stores that reach the load, and only them.** -/
theorem Prog.mem_storesReaching (prog : Prog) (hg : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    {d : Pos} : d ∈ prog.storesReaching ↔ prog.Reaches prog.ret prog.pos d := by
  constructor
  · intro h
    rcases Prog.storesWalk_sound prog (prog.n + 1) prog.ret prog.pos [] [] d h with h | h
    · simp at h
    · exact h
  · exact Prog.storesWalk_complete prog hg

end Molint.LocalStore
