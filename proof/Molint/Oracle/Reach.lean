import Std.Data.HashSet

/-!
# The states a graph can reach

A run of a graph is a list of visits, and the runs of a function that loops
are too many to list. What a run still has to do depends only on the block
it stands in and on what it has computed so far, which a model reads as a
*state*. The oracle lists the states a run can reach, and each state once.

A model gives a first state `init` and the states `succ s` that follow `s`.
`saturate` is a worklist search: it keeps the states found, takes one off the
list of those not yet followed, and adds the new states that follow it. When
the list is empty every state found has been followed, so the set found is
closed under `succ`. The two theorems say it is the set:

* `saturate_sound`: a state found is reachable, whatever the fuel;
* `saturate_complete`: a search that ended with the worklist empty found every
  reachable state.

A model proves one thing of its own: that a state is reachable exactly when
some run reaches it.
-/

namespace Molint.Oracle

open Std

variable {σ : Type} [BEq σ] [Hashable σ] [LawfulBEq σ]

/-- The states reached from `init` by following `succ`. -/
inductive Reachable (init : σ) (succ : σ → List σ) : σ → Prop where
  | init : Reachable init succ init
  | step {s t : σ} : Reachable init succ s → t ∈ succ s → Reachable init succ t

/-- Adds the states of the list that are not found yet, to the set and to
the worklist. -/
def addNew (seen : HashSet σ) (work : List σ) : List σ → HashSet σ × List σ
  | [] => (seen, work)
  | t :: ts =>
    if seen.contains t then addNew seen work ts
    else addNew (seen.insert t) (t :: work) ts

/-- A worklist search of at most `fuel` steps: the states found, and the
worklist that is left. -/
def saturate (succ : σ → List σ) : Nat → HashSet σ → List σ → HashSet σ × List σ
  | 0, seen, work => (seen, work)
  | _ + 1, seen, [] => (seen, [])
  | fuel + 1, seen, s :: rest =>
    let step := addNew seen rest (succ s)
    saturate succ fuel step.1 step.2

theorem addNew_spec [LawfulHashable σ] :
    ∀ (ts : List σ) (seen : HashSet σ) (work : List σ),
      work.Nodup → (∀ x ∈ work, x ∈ seen) →
      let r := addNew seen work ts
      (∀ s ∈ seen, s ∈ r.1) ∧ (∀ t ∈ ts, t ∈ r.1) ∧ (∀ x ∈ r.1, x ∈ seen ∨ x ∈ ts) ∧
      (∀ x ∈ work, x ∈ r.2) ∧ (∀ x ∈ r.2, x ∈ r.1) ∧ r.2.Nodup ∧
      (∀ x ∈ r.1, x ∉ seen → x ∈ r.2) ∧ (∀ x ∈ r.2, x ∈ work ∨ (x ∈ ts ∧ x ∉ seen)) := by
  intro ts
  induction ts with
  | nil =>
    intro seen work hnd hw
    simp only [addNew]
    refine ⟨fun s h => h, by simp, fun x h => .inl h, fun x h => h, hw, hnd,
      fun x h hn => absurd h hn, fun x h => .inl h⟩
  | cons t ts ih =>
    intro seen work hnd hw
    by_cases ht : seen.contains t = true
    · simp only [addNew, ht, ite_true]
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih seen work hnd hw
      refine ⟨h1, ?_, ?_, h4, h5, h6, h7, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h1 _ (HashSet.contains_iff_mem.mp ht)
        · exact h2 x hx
      · intro x hx
        rcases h3 x hx with h | h
        · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · intro x hx
        rcases h8 x hx with h | ⟨h, hn⟩
        · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h, hn⟩
    · have ht' : t ∉ seen := fun h => ht (HashSet.contains_iff_mem.mpr h)
      simp only [addNew, ht, ite_false, Bool.false_eq_true]
      have hnd' : (t :: work).Nodup := by
        refine List.nodup_cons.mpr ⟨fun h => ht' (hw t h), hnd⟩
      have hw' : ∀ x ∈ t :: work, x ∈ seen.insert t := by
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact HashSet.mem_insert.mpr (.inl (by simp))
        · exact HashSet.mem_insert.mpr (.inr (hw x hx))
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih (seen.insert t) (t :: work) hnd' hw'
      refine ⟨?_, ?_, ?_, ?_, h5, h6, ?_, ?_⟩
      · intro s hs
        exact h1 s (HashSet.mem_insert.mpr (.inr hs))
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact h1 _ (HashSet.mem_insert.mpr (.inl (by simp)))
        · exact h2 x hx
      · intro x hx
        rcases h3 x hx with h | h
        · rcases HashSet.mem_insert.mp h with h | h
          · have : t = x := by simpa using h
            exact .inr (by simp [this])
          · exact .inl h
        · exact .inr (List.mem_cons_of_mem _ h)
      · intro x hx
        exact h4 x (List.mem_cons_of_mem _ hx)
      · intro x hx hn
        by_cases hxt : x = t
        · subst hxt
          exact h4 _ (by simp)
        · have : x ∉ seen.insert t := by
            intro h
            rcases HashSet.mem_insert.mp h with h | h
            · exact hxt (by simpa using h : t = x).symm
            · exact hn h
          exact h7 x hx this
      · intro x hx
        rcases h8 x hx with h | ⟨h, hn⟩
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inr ⟨by simp, ht'⟩
          · exact .inl h
        · exact .inr ⟨List.mem_cons_of_mem _ h, fun hs => hn (HashSet.mem_insert.mpr (.inr hs))⟩

/-- What a search keeps true at every step. -/
structure Inv (init : σ) (succ : σ → List σ) (seen : HashSet σ) (work : List σ) : Prop where
  initSeen : init ∈ seen
  reach : ∀ s ∈ seen, Reachable init succ s
  workSeen : ∀ s ∈ work, s ∈ seen
  nodup : work.Nodup
  closed : ∀ s ∈ seen, s ∉ work → ∀ t ∈ succ s, t ∈ seen

theorem saturate_inv [LawfulHashable σ] (init : σ) (succ : σ → List σ) :
    ∀ (fuel : Nat) (seen : HashSet σ) (work : List σ), Inv init succ seen work →
      Inv init succ (saturate succ fuel seen work).1 (saturate succ fuel seen work).2 := by
  intro fuel
  induction fuel with
  | zero => intro seen work h; exact h
  | succ fuel ih =>
    intro seen work h
    match work with
    | [] => simpa [saturate] using h
    | s :: rest =>
      simp only [saturate]
      have hs : s ∈ seen := h.workSeen s (by simp)
      have hnd : rest.Nodup := (List.nodup_cons.mp h.nodup).2
      have hsr : s ∉ rest := (List.nodup_cons.mp h.nodup).1
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
        addNew_spec (succ s) seen rest hnd (fun x hx => h.workSeen x (List.mem_cons_of_mem _ hx))
      refine ih _ _ ⟨h1 _ h.initSeen, ?_, h5, h6, ?_⟩
      · intro x hx
        rcases h3 x hx with hx | hx
        · exact h.reach x hx
        · exact .step (h.reach s hs) hx
      · intro x hx hn
        by_cases hxs : x = s
        · subst hxs
          intro t ht
          exact h2 t ht
        · intro t ht
          by_cases hxold : x ∈ seen
          · have : x ∉ s :: rest := by
              intro hm
              rcases List.mem_cons.mp hm with hm | hm
              · exact hxs hm
              · exact hn (h4 x hm)
            exact h1 t (h.closed x hxold this t ht)
          · exact absurd (h7 x hx hxold) hn

theorem inv_start [LawfulHashable σ] (init : σ) (succ : σ → List σ) :
    Inv init succ ((∅ : HashSet σ).insert init) [init] where
  initSeen := HashSet.mem_insert.mpr (.inl (by simp))
  reach := by
    intro s hs
    rcases HashSet.mem_insert.mp hs with h | h
    · have : init = s := by simpa using h
      subst this
      exact .init
    · simp [HashSet.contains_iff_mem.symm] at h
  workSeen := by
    intro s hs
    have : s = init := by simpa using hs
    subst this
    exact HashSet.mem_insert.mpr (.inl (by simp))
  nodup := by simp
  closed := by
    intro s _ hn
    exact absurd (by
      rcases HashSet.mem_insert.mp ‹s ∈ _› with h | h
      · have : init = s := by simpa using h
        simp [this]
      · simp [HashSet.contains_iff_mem.symm] at h) hn

/-- The states that a search from `init` found, and whether it ran out of
fuel before its worklist was empty. -/
def search (init : σ) (succ : σ → List σ) (fuel : Nat) : HashSet σ × Bool :=
  let r := saturate succ fuel ((∅ : HashSet σ).insert init) [init]
  (r.1, r.2.isEmpty)

/-- **A state that the search found is reachable**, whatever the fuel. -/
theorem search_sound [LawfulHashable σ] (init : σ) (succ : σ → List σ) (fuel : Nat) :
    ∀ s ∈ (search init succ fuel).1, Reachable init succ s :=
  (saturate_inv init succ fuel _ _ (inv_start init succ)).reach

/-- **A search that emptied its worklist found every reachable state**, and
the fuel need not be known. -/
theorem search_complete [LawfulHashable σ] (init : σ) (succ : σ → List σ) (fuel : Nat)
    (hdone : (search init succ fuel).2 = true) :
    ∀ s, Reachable init succ s → s ∈ (search init succ fuel).1 := by
  have hinv := saturate_inv init succ fuel _ _ (inv_start init succ)
  have hnil : (saturate succ fuel ((∅ : HashSet σ).insert init) [init]).2 = [] := by
    simpa [search] using hdone
  intro s hs
  induction hs with
  | init => exact hinv.initSeen
  | step _ ht ih =>
    exact hinv.closed _ ih (by rw [hnil]; simp) _ ht

end Molint.Oracle
