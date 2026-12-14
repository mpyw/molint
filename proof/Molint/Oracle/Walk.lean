/-!
# A search over the runs of a graph

The oracle holds each model's run semantics to real executions, so it needs
the set of values the model's runs give. This file is the search, for any
model whose runs are lists of visits that are extended one visit at a time
and whose set of runs is closed under dropping the latest visit. A model
says what an *ok* run is (a valid walk within a budget of calls), which
visits `ext` offers to extend a run, and what `rec` reads from a run. The
search lists the values of every ok run, and says whether it was cut by its
fuel. The two theorems say the list is the set:

* `walk_sound`: a value listed is read from an ok run, whatever the fuel;
* `walk_complete`: a search that was not cut lists the value of every ok
  run.

A model proves one fact about its own `ext`: it offers exactly the visits
that keep a run ok.
-/

namespace Molint.Oracle

variable {V O : Type} [DecidableEq O]

/-- The values read from the runs that extend `path` by at most `fuel` more
visits, and whether some run could go on past that. -/
def walk (ext : List V → List V) (rec : List V → List O) : Nat → List V → List O × Bool
  | 0, path => ((rec path).eraseDups, !(ext path).isEmpty)
  | fuel + 1, path =>
    let sub := (ext path).map fun v => walk ext rec fuel (v :: path)
    ((rec path ++ (sub.map Prod.fst).flatten).eraseDups, sub.any Prod.snd)

/-- **A value that the walk lists is read from an ok run**, whatever the
fuel, cut or not. -/
theorem walk_sound (ok : List V → Prop) (ext : List V → List V) (rec : List V → List O)
    (hext : ∀ path v, ok path → v ∈ ext path → ok (v :: path)) :
    ∀ (fuel : Nat) (path : List V), ok path → ∀ o ∈ (walk ext rec fuel path).1,
      ∃ q, ok q ∧ o ∈ rec q := by
  intro fuel
  induction fuel with
  | zero =>
    intro path hok o h
    simp only [walk, List.mem_eraseDups] at h
    exact ⟨path, hok, h⟩
  | succ fuel ih =>
    intro path hok o h
    simp only [walk, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map] at h
    rcases h with h | ⟨l, ⟨sub, ⟨v, hv, rfl⟩, rfl⟩, hl⟩
    · exact ⟨path, hok, h⟩
    · exact ih (v :: path) (hext path v hok hv) o hl

/-- A run that is ok has every earlier run ok: the visits before it. -/
theorem ok_suffix (ok : List V → Prop) (hpre : ∀ path v, ok (v :: path) → ok path) :
    ∀ (e path : List V), ok (e ++ path) → ok path := by
  intro e
  induction e with
  | nil => intro path h; exact h
  | cons w e ih => intro path h; exact ih path (hpre _ w h)

/-- Induction from the back of a list, which is where a run is extended
first: a run lists its latest visit first. -/
@[elab_as_elim]
theorem snoc_induction {α : Type} {P : List α → Prop} (nil : P [])
    (snoc : ∀ l a, P l → P (l ++ [a])) : ∀ l, P l := by
  intro l
  suffices h : ∀ r : List α, P r.reverse by simpa using h l.reverse
  intro r
  induction r with
  | nil => exact nil
  | cons a r ih => simpa using snoc _ a ih

/-- **A walk that was not cut lists the value of every ok run** that extends
the one it started from. The fuel need not be known: a longer ok run would
have made the walk cut. -/
theorem walk_complete (ok : List V → Prop) (ext : List V → List V) (rec : List V → List O)
    (hpre : ∀ path v, ok (v :: path) → ok path)
    (hext : ∀ path v, ok path → (v ∈ ext path ↔ ok (v :: path))) :
    ∀ (fuel : Nat) (path : List V), (walk ext rec fuel path).2 = false →
      ∀ (e : List V), ok (e ++ path) → ∀ o ∈ rec (e ++ path), o ∈ (walk ext rec fuel path).1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro path hcut e
    induction e using snoc_induction with
    | nil =>
      intro _ o ho
      simp only [walk, List.mem_eraseDups]
      simpa using ho
    | snoc e v _ =>
      intro hok _ _
      have hok' : ok (e ++ v :: path) := by simpa using hok
      have hv : ok (v :: path) := ok_suffix ok hpre e (v :: path) hok'
      have hmem : v ∈ ext path := (hext path v (hpre path v hv)).mpr hv
      have : (ext path).isEmpty = true := by simpa [walk] using hcut
      rw [List.isEmpty_iff] at this
      rw [this] at hmem
      cases hmem
  | succ fuel ih =>
    intro path hcut e
    induction e using snoc_induction with
    | nil =>
      intro _ o ho
      simp only [walk, List.mem_eraseDups, List.mem_append]
      exact .inl (by simpa using ho)
    | snoc e v _ =>
      intro hok o ho
      have hok' : ok (e ++ v :: path) := by simpa using hok
      have hv : ok (v :: path) := ok_suffix ok hpre e (v :: path) hok'
      have hmem : v ∈ ext path := (hext path v (hpre path v hv)).mpr hv
      have hsub : (walk ext rec fuel (v :: path)).2 = false := by
        simp only [walk, List.any_eq_false, List.mem_map] at hcut
        have := hcut _ ⟨v, hmem, rfl⟩
        simpa using this
      have := ih (v :: path) hsub e hok' o (by simpa using ho)
      simp only [walk, List.mem_eraseDups, List.mem_append, List.mem_flatten, List.mem_map]
      exact .inr ⟨_, ⟨_, ⟨v, hmem, rfl⟩, rfl⟩, this⟩

end Molint.Oracle
