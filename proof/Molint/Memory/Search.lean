import Molint.Memory.Brute

/-!
# The bounded search over runs is exact

`Prog.search` (`Brute.lean`) lists the runs of at most `depth` visits. This
file proves what the counterexample theorems and the differential test use
it for:

* `Prog.search_sound`: a run that it finds returns the pair;
* `Prog.no_run_of_search`: on a program whose blocks are ranked, so that no
  run is longer than `depth`, a search that finds nothing proves that no run
  returns the pair.
-/

namespace Molint.Memory

open Molint.Pairing (Visit here)

theorem Prog.edges_some {prog : Prog} {b k : Nat} {e : Edge}
    (h : (prog.edges b)[k]? = some e) : b < prog.n ∧ k < (prog.edges b).length := by
  unfold Prog.edges at h ⊢
  cases hb : prog.blocks[b]? with
  | none => simp [hb] at h
  | some blk =>
    simp only [hb] at h ⊢
    exact ⟨by unfold Prog.n; exact (List.getElem?_eq_some_iff.mp hb).1,
      (List.getElem?_eq_some_iff.mp h).1⟩

/-- A visit of a valid run is one `Prog.next` lists. -/
theorem Prog.mem_next {prog : Prog} {v : Visit} {rest : List Visit}
    (h : ∃ e, (prog.edges v.blk)[v.k]? = some e ∧ e.pred = here rest) :
    v ∈ prog.next rest := by
  obtain ⟨e, he, hp⟩ := h
  obtain ⟨hb, hk⟩ := Prog.edges_some he
  unfold Prog.next
  simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
  refine ⟨v.blk, hb, v.k, hk, ?_⟩
  simp [he, hp]

theorem Prog.returnsB_iff {prog : Prog} {path : List Visit} (hv : Valid prog path) :
    prog.returnsB path = true ↔ prog.Returns path := by
  unfold Prog.returnsB Prog.Returns
  simp only [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨hv, h1, ?_, h3⟩
    cases h : prog.evalAlt (prog.trace path) prog.retP prog.retCheck false with
    | none => simp [h] at h2
    | some v => simp only [h] at h2; exact ⟨v, rfl, h2⟩
  · rintro ⟨-, h1, ⟨v, hv, hr⟩, h3⟩
    refine ⟨⟨h1, ?_⟩, h3⟩
    simp [hv, hr]

/-- A run that the search finds returns the pair. -/
theorem Prog.search_sound {prog : Prog} : ∀ {d : Nat} {path : List Visit},
    Valid prog path → prog.search d path = true → ∃ q, prog.Returns q
  | 0, path, hv, h => ⟨path, (Prog.returnsB_iff hv).mp (by simpa [Prog.search] using h)⟩
  | d + 1, path, hv, h => by
    simp only [Prog.search, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with h | ⟨v, hmem, h⟩
    · exact ⟨path, (Prog.returnsB_iff hv).mp h⟩
    · unfold Prog.next at hmem
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hmem
      obtain ⟨c, hc, k, hk, hvk⟩ := hmem
      cases he : (prog.edges c)[k]? with
      | none => simp [he] at hvk
      | some e =>
        simp only [he, Option.map_some, beq_iff_eq, Option.some.injEq] at hvk
        by_cases hp : e.pred = here path
        · simp only [hp, ite_true, Option.some.injEq] at hvk
          subst hvk
          exact Prog.search_sound (d := d) (Valid.cons hv ⟨e, he, hp⟩) h
        · simp [hp] at hvk

theorem Valid.suffix {prog : Prog} : ∀ {a b : List Visit}, Valid prog (a ++ b) → Valid prog b
  | [], _, h => h
  | _ :: _, _, .cons h _ => Valid.suffix h

/-- A search that finds nothing excludes every run that extends `path` by at
most `d` visits. -/
theorem Prog.search_none {prog : Prog} : ∀ {d : Nat} {path : List Visit},
    prog.search d path = false → ∀ vs : List Visit, vs.length ≤ d →
      Valid prog (vs ++ path) → ¬ prog.Returns (vs ++ path)
  | 0, path, h, vs, hl, hv => by
    have : vs = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
    subst this
    intro hr
    have := (Prog.returnsB_iff hv).mpr hr
    simp [Prog.search] at h
    simp_all
  | d + 1, path, h, vs, hl, hv => by
    simp only [Prog.search, Bool.or_eq_false_iff, List.any_eq_false] at h
    obtain ⟨h0, h1⟩ := h
    rcases List.eq_nil_or_concat vs with rfl | ⟨vs', v, rfl⟩
    · intro hr
      have := (Prog.returnsB_iff hv).mpr hr
      simp_all
    · have hv' : Valid prog (vs' ++ (v :: path)) := by simpa using hv
      have hvv : Valid prog (v :: path) := Valid.suffix hv'
      cases hvv with
      | cons hp he =>
        have hmem := Prog.mem_next (v := v) he
        have := h1 v hmem
        have hl' : vs'.length ≤ d := by simpa using hl
        have := Prog.search_none (by simpa using this) vs' hl' hv'
        simpa using this

/-- The rank of a block: it grows along every edge. -/
def Prog.ranked (prog : Prog) (r : Nat → Nat) : Bool :=
  (List.range prog.n).all fun b => (prog.edges b).all fun e => decide (r e.pred < r b)

theorem Prog.ranked_valid {prog : Prog} {r : Nat → Nat} (hr : prog.ranked r = true) :
    ∀ {path : List Visit}, Valid prog path → path.length + r 0 ≤ r (here path)
  | [], _ => by simp [here]
  | v :: rest, .cons hv ⟨e, he, hp⟩ => by
    have ih := Prog.ranked_valid hr hv
    obtain ⟨hb, hk⟩ := Prog.edges_some he
    unfold Prog.ranked at hr
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hr
    have hlt := hr v.blk hb e (List.mem_of_getElem? he)
    rw [hp] at hlt
    simp only [List.length_cons, here]
    omega

theorem Prog.here_lt {prog : Prog} (hn : 0 < prog.n) :
    ∀ {path : List Visit}, Valid prog path → here path < prog.n
  | [], _ => by simpa [here] using hn
  | v :: _, .cons _ ⟨_, he, _⟩ => (Prog.edges_some he).1

/-- **On a program whose blocks are ranked below `d`, a search to depth `d`
that finds nothing proves that no run returns the pair.** -/
theorem Prog.no_run_of_search {prog : Prog} {r : Nat → Nat} {d : Nat}
    (hn : 0 < prog.n) (hr : prog.ranked r = true) (h0 : r 0 = 0)
    (hd : (List.range prog.n).all (fun b => decide (r b ≤ d)) = true)
    (h : prog.search d [] = false) : ¬ ∃ path, prog.Returns path := by
  rintro ⟨path, hret⟩
  have hv := hret.1
  have hlt := Prog.here_lt hn hv
  have h1 := Prog.ranked_valid hr hv
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hd
  have := hd _ hlt
  exact Prog.search_none h path (by omega) (by simpa using hv) (by simpa using hret)

end Molint.Memory
