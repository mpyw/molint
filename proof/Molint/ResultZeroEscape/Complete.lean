import Molint.ResultZeroEscape.Paths

/-!
# A run that reads the stored zero is reported

The proof carries an invariant along the run. At each slot the state says
what is known of where `r` came from, and each fact is a statement about the
paths of the graph that `Paths.lean` ties to the rule:

* `out`: some instruction that uses the address is before this slot;
* `src = some sl` and `quiet`: the walk back from this slot finds the store
  `sl`, since nothing since that store stopped it;
* `src = some sl` and `srcOut`: some instruction that uses the address was
  before `sl`.
-/

namespace Molint.ResultZeroEscape

/-- What a state at slot `p` knows. -/
def Inv (prog : Prog) (p : Slot) (s : St) : Prop :=
  (s.out = true → prog.EscBefore p.1 p.2) ∧
  ∀ sl, s.src = some sl →
    (s.quiet = true → Hit prog p.1 p.2 sl) ∧
    (s.srcOut = true → prog.EscBefore sl.1 sl.2) ∧
    ∃ z, prog.opAt sl = .store z ∧ s.zero = z

theorem Inv.init (prog : Prog) (p : Slot) : Inv prog p St.init := by
  refine ⟨fun h => by simp [St.init] at h, fun sl h => by simp [St.init] at h⟩

/-- One instruction keeps the invariant. -/
theorem Inv.exec {prog : Prog} {p p' : Slot} {s s1 : St} (hn : Next prog p p')
    (hx : Exec p (prog.opAt p) s s1) (hi : Inv prog p s) : Inv prog p' s1 := by
  obtain ⟨hout, hsrc⟩ := hi
  have hna : ∀ {o : Op}, prog.opAt p = o → o ≠ .alloc → prog.opAt p ≠ .alloc :=
    fun h1 h2 => h1 ▸ h2
  generalize hop : prog.opAt p = op at hx
  cases hx with
  | plain =>
    have hc : (prog.opAt p).clean = true := by rw [hop]; rfl
    refine ⟨fun h => EscBefore.next hn (hna hop (by simp)) (hout h), fun sl hsl => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsrc sl hsl
    exact ⟨fun hq => Hit.next hn hc (h1 hq), h2, h3⟩
  | read =>
    have hc : (prog.opAt p).clean = true := by rw [hop]; rfl
    refine ⟨fun h => EscBefore.next hn (hna hop (by simp)) (hout h), fun sl hsl => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsrc sl hsl
    exact ⟨fun hq => Hit.next hn hc (h1 hq), h2, h3⟩
  | hold =>
    have hc : (prog.opAt p).clean = true := by rw [hop]; rfl
    have he : (prog.opAt p).escapes = true := by rw [hop]; rfl
    refine ⟨fun _ => EscBefore.self hn he, fun sl hsl => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hsrc sl hsl
    exact ⟨fun hq => Hit.next hn hc (h1 hq), h2, h3⟩
  | alloc => exact Inv.init prog p'
  | store z =>
    refine ⟨fun h => EscBefore.next hn (hna hop (by simp)) (hout h), fun sl hsl => ?_⟩
    simp only [Option.some.injEq] at hsl
    subst hsl
    exact ⟨fun _ => Hit.store hn hop, fun h => hout h, z, hop, rfl⟩
  | callKeep =>
    refine ⟨fun h => EscBefore.next hn (hna hop (by simp)) (hout h), fun sl hsl => ?_⟩
    obtain ⟨_, h2, h3⟩ := hsrc sl hsl
    exact ⟨fun hq => by simp at hq, h2, h3⟩
  | callWrite z h =>
    refine ⟨fun h => EscBefore.next hn (hna hop (by simp)) (hout h), fun sl hsl => ?_⟩
    simp at hsl
  | passKeep =>
    have he : (prog.opAt p).escapes = true := by rw [hop]; rfl
    refine ⟨fun _ => EscBefore.self hn he, fun sl hsl => ?_⟩
    obtain ⟨_, h2, h3⟩ := hsrc sl hsl
    exact ⟨fun hq => by simp at hq, h2, h3⟩
  | passWrite z =>
    have he : (prog.opAt p).escapes = true := by rw [hop]; rfl
    refine ⟨fun _ => EscBefore.self hn he, fun sl hsl => ?_⟩
    simp at hsl

/-- The invariant holds along any run. -/
theorem Inv.along {prog : Prog} :
    ∀ (ps : List Slot) (p q : Slot) (s s' : St),
      Along prog p ps q → Runs prog ps s s' → Inv prog p s → Inv prog q s'
  | [], p, q, s, s', ha, hr, hi => by
    cases ha
    cases hr
    exact hi
  | _ :: ps, p, q, s, s', ha, hr, hi => by
    cases ha with
    | cons hn ha' =>
      cases hr with
      | cons hx hr' => exact Inv.along ps _ q _ s' ha' hr' (Inv.exec hn hx hi)

/-- **A run that reads the zero a store wrote, after the address escaped and
with no code in between, is reported.** The run is any run, and the holder is
free to do anything before the store. -/
theorem Prog.reports_complete (prog : Prog) (hl : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    {rd : Slot} {ps : List Slot} {s : St} {st : Slot}
    (hrd : prog.opAt rd = .read) (hps : Along prog (0, 0) ps rd)
    (hs : Runs prog ps St.init s) (hr : s.reads st) :
    prog.reports st.1 st.2 = true := by
  obtain ⟨hz, hsrc, hso, hq⟩ := hr
  obtain ⟨h1, h2, z, hz', hzz⟩ := (Inv.along ps _ _ _ _ hps hs (Inv.init prog _)).2 st hsrc
  have hzt : z = true := by rw [← hzz]; exact hz
  subst hzt
  have hhit := h1 hq
  have hesc := h2 hso
  unfold Prog.reports
  simp only [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
  refine ⟨⟨hz', ?_⟩, (Prog.escapeBefore_iff prog).mpr hesc⟩
  unfold Prog.readStores
  rw [List.mem_flatMap]
  exact ⟨rd, Prog.mem_reads.mpr hrd, (Prog.hits_iff prog hl).mpr hhit⟩

end Molint.ResultZeroEscape
