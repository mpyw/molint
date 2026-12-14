import Molint.Pairing.Graph

/-!
# Soundness of the pairing rule, for every graph and every path

`Prog.reports prog` means that some run returns a nil pointer that the rule
reports, together with the bad constant as its second result.

The proof follows the rule. A pair `(p, g)` read at block `c` is reported
only when the pair read along one edge of the block `blk` of its φ-node is,
at the block `q` that edge comes from. From a run that reaches `q` with the
operands of that edge, a run that reaches `c` is `q`, `blk` entered by that
edge, and then any walk from `blk` to `c` that does not enter `blk` again.
The value of a φ-node in a run is the operand of its block's latest visit,
so that walk changes nothing the pair reads. A pair with no φ-node in it
holds in any run that reaches `c`, and `Prog.wf` makes every block reachable.

What `Prog.wf` must give is each step of that argument: that `blk` reaches
`c` (so that a walk exists), that both φ-nodes of a pair are in one block
(so that one edge reads both), and that no check is dead (so that a check
that `u == nil` on a value that is not nil does not make the rule report).
-/

namespace Molint.Pairing

/-- The pointer of the pair is a nil that the rule reports in `path`. -/
def Alt.Reported (prog : Prog) (path : List Visit) (a : Alt) : Prop :=
  ∃ v, a.eval prog path = some v ∧ v.reportable = true

/-- The pair holds at block `c`: some run stands in `c`, with the pointer a
reported nil and the second result the bad constant. -/
def Sat (prog : Prog) (c : Nat) (p : Alt) (g : SRef) : Prop :=
  ∃ path, Valid prog path ∧ here path = c ∧ p.Reported prog path ∧
    evalS prog path g = some .bad

/-- What the rule needs of a pair read at block `c`. -/
structure Pos (prog : Prog) (c : Nat) (p : Alt) (g : SRef) : Prop where
  lt : c < prog.n
  placedP : p.ref.placed prog c = true
  placedS : g.placed prog c = true
  coh : p.ref.coh g = true
  dead : p.ref.deadFree p.check = true

theorem isNil_idem (v : PV) :
    (Check.isNil.apply v).bind Check.isNil.apply = Check.isNil.apply v := by
  cases v <;> simp [Check.apply]

theorem bind_absent (o : Option PV) : o.bind Check.absent.apply = o := by
  cases o <;> simp [Check.apply]

/-- The three ways a settled pair, that the check did not stop, comes
about. -/
theorem settle_cases {a a' : Alt} (h : a.settle = (a', false)) :
    (a.check = .absent ∧ a' = a) ∨
    (a.check = .isNil ∧ (∃ z, a.ref = .phi z) ∧
      a' = { ref := a.ref, check := .absent, flag := true }) ∨
    (a.check = .isNil ∧ (∀ z, a.ref ≠ .phi z) ∧
      a' = { ref := .nilC, check := .absent, flag := a.flag }) := by
  obtain ⟨ref, check, flag⟩ := a
  cases check <;> cases ref <;> simp [Alt.settle] at h ⊢ <;> subst h <;> simp

theorem settle_absent {a a' : Alt} (h : a.settle = (a', false)) : a'.check = .absent := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp_all

theorem settle_ref {a a' : Alt} (h : a.settle = (a', false)) :
    a'.ref = a.ref ∨ (a'.ref = .nilC ∧ ∀ z, a.ref ≠ .phi z) := by
  rcases settle_cases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, hz, rfl⟩
  · simp
  · simp
  · exact .inr ⟨rfl, hz⟩

/-- Settling a check keeps a report: what the settled pair reports, the pair
as it was read reports, so long as the check can pass. -/
theorem settle_reported {prog : Prog} {path : List Visit} {a a' : Alt}
    (h : a.settle = (a', false)) (hd : a.ref.deadFree a.check = true)
    (hr : a'.Reported prog path) : a.Reported prog path := by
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
  · rcases hr' : a.ref with _ | _ | _ | z
    · refine ⟨.nilC, ?_, rfl⟩
      cases hf : a.flag <;> simp [Alt.eval, hr', hc, evalP, Check.apply, hf]
    · simp [hr', hc, PRef.deadFree] at hd
    · refine ⟨.nilChecked, ?_, rfl⟩
      cases hf : a.flag <;> simp [Alt.eval, hr', hc, evalP, Check.apply, hf]
    · exact absurd hr' (hnp z)

theorem isBad_reported {prog : Prog} {path : List Visit} {p : Alt}
    (hc : p.check = .absent) (hb : p.isBad = true) (hnp : ∀ z, p.ref ≠ .phi z) :
    p.Reported prog path := by
  unfold Alt.isBad at hb
  rcases hr : p.ref with _ | _ | _ | z
  · refine ⟨.nilC, ?_, rfl⟩
    cases hf : p.flag <;> simp [Alt.eval, hr, hc, evalP, Check.apply, hf]
  · simp [hr, PRef.mayBeNil] at hb
  · simp [hr] at hb
    refine ⟨.nilChecked, ?_, rfl⟩
    simp [Alt.eval, hr, hc, evalP, Check.apply, hb]
  · exact absurd hr (hnp z)

theorem isBad_s {g : SRef} (h : g.isBad = true) : g = .bad := by
  cases g <;> simp_all [SRef.isBad]

theorem edgeLoop_true (rec : List Key → Alt → SRef → Bool × List Key) (prog : Prog)
    (blk : Nat) (p : Alt) (g : SRef) :
    ∀ (ks : List Nat) (seen : List Key), (edgeLoop rec prog blk p g ks seen).1 = true →
      ∃ k ∈ ks, ∃ s, (rec s (p.step prog blk k) (g.step prog blk k)).1 = true
  | [], seen, h => by simp [edgeLoop] at h
  | k :: ks, seen, h => by
    simp only [edgeLoop] at h
    by_cases hr : (rec seen (p.step prog blk k) (g.step prog blk k)).1 = true
    · exact ⟨k, by simp, seen, hr⟩
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨k', hk', s, hs⟩ := edgeLoop_true rec prog blk p g ks _ h
      exact ⟨k', List.mem_cons_of_mem _ hk', s, hs⟩

theorem blockOf_some {p : Alt} {g : SRef} {blk : Nat} (h : blockOf p g = some blk) :
    g = .phi blk ∨ ((∀ z, g ≠ .phi z) ∧ p.ref = .phi blk) := by
  unfold blockOf at h
  cases g with
  | phi z => simp at h; exact .inl (by rw [h])
  | bad | good | out =>
    right
    refine ⟨by simp, ?_⟩
    rcases hr : p.ref with _ | _ | _ | z <;> simp [hr] at h
    rw [h]

theorem Prog.pairBlock_coh (prog : Prog) {p : Alt} {g : SRef} (h : p.ref.coh g = true) :
    prog.pairBlock p g = blockOf p g := by
  unfold Prog.pairBlock
  rcases hr : p.ref with _ | _ | _ | w <;> cases g <;> simp_all [PRef.coh, blockOf]

theorem Prog.pairBlock_none (prog : Prog) {p : Alt} {g : SRef} :
    prog.pairBlock p g = none ↔ blockOf p g = none := by
  unfold Prog.pairBlock blockOf
  rcases hr : p.ref with _ | _ | _ | w <;> cases g <;> simp <;> split <;> simp

theorem Prog.pairBlock_some (prog : Prog) {p : Alt} {g : SRef} {blk : Nat}
    (h : prog.pairBlock p g = some blk) : g = .phi blk ∨ p.ref = .phi blk := by
  unfold Prog.pairBlock blockOf at h
  rcases hr : p.ref with _ | _ | _ | w <;> cases g <;> simp [hr] at h <;>
    (try split at h) <;> simp_all

theorem blockOf_none {p : Alt} {g : SRef} (h : blockOf p g = none) :
    (∀ z, g ≠ .phi z) ∧ (∀ z, p.ref ≠ .phi z) := by
  unfold blockOf at h
  cases g with
  | phi z => simp at h
  | bad | good | out =>
    refine ⟨by simp, ?_⟩
    rcases hr : p.ref with _ | _ | _ | z <;> simp [hr] at h <;> simp

theorem Alt.step_phi (prog : Prog) {p : Alt} {blk k : Nat} {e : Edge}
    (hr : p.ref = .phi blk) (he : (prog.edges blk)[k]? = some e) :
    p.step prog blk k = { ref := e.uop, check := e.ucheck, flag := p.flag } := by
  simp [Alt.step, hr, he]

theorem Alt.step_const (prog : Prog) {p : Alt} {blk k : Nat} (hr : ∀ z, p.ref ≠ .phi z) :
    p.step prog blk k = p := by
  unfold Alt.step
  rcases h : p.ref with _ | _ | _ | z
  · rfl
  · rfl
  · rfl
  · exact absurd h (hr z)

theorem SRef.step_phi (prog : Prog) {g : SRef} {blk k : Nat} {e : Edge}
    (hr : g = .phi blk) (he : (prog.edges blk)[k]? = some e) :
    g.step prog blk k = e.sop := by
  simp [SRef.step, hr, he]

theorem SRef.step_const (prog : Prog) {g : SRef} {blk k : Nat} (hr : ∀ z, g ≠ .phi z) :
    g.step prog blk k = g := by
  cases g with
  | phi z => exact absurd rfl (hr z)
  | _ => rfl

theorem PRef.placed_const {prog : Prog} {q : Nat} {r : PRef} (h : ∀ z, r ≠ .phi z) :
    r.placed prog q = true := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => rfl

theorem SRef.placed_const {prog : Prog} {q : Nat} {r : SRef} (h : ∀ z, r ≠ .phi z) :
    r.placed prog q = true := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => rfl

theorem PRef.coh_left {r : PRef} (s : SRef) (h : ∀ z, r ≠ .phi z) : r.coh s = true := by
  cases r with
  | phi z => exact absurd rfl (h z)
  | _ => rfl

theorem PRef.coh_right (r : PRef) {s : SRef} (h : ∀ z, s ≠ .phi z) : r.coh s = true := by
  cases s with
  | phi z => exact absurd rfl (h z)
  | _ => cases r <;> rfl

theorem PRef.deadFree_absent (r : PRef) : r.deadFree .absent = true := by
  cases r <;> rfl

/-- Settling a check keeps what the rule needs of a pair. -/
theorem Pos.settle {prog : Prog} {c : Nat} {p0 p : Alt} {g : SRef}
    (hpos : Pos prog c p0 g) (hs : p0.settle = (p, false)) : Pos prog c p g := by
  have hcheck : p.check = .absent := settle_absent hs
  refine ⟨hpos.lt, ?_, hpos.placedS, ?_, by rw [hcheck]; exact PRef.deadFree_absent _⟩
  · rcases settle_ref hs with h' | ⟨h', _⟩
    · rw [h']; exact hpos.placedP
    · rw [h']; rfl
  · rcases settle_ref hs with h' | ⟨h', hnp⟩
    · rw [h']; exact hpos.coh
    · exact PRef.coh_left _ (by rw [h']; simp)

/-- Which of the pair is a φ-node of the block the rule takes. -/
theorem blockOf_cases {p : Alt} {g : SRef} {blk : Nat} (h : blockOf p g = some blk)
    (hc : p.ref.coh g = true) :
    (p.ref = .phi blk ∨ ∀ z, p.ref ≠ .phi z) ∧ (g = .phi blk ∨ ∀ z, g ≠ .phi z) ∧
      (p.ref = .phi blk ∨ g = .phi blk) := by
  rcases blockOf_some h with hg | ⟨hgn, hp⟩
  · subst hg
    refine ⟨?_, .inl rfl, .inr rfl⟩
    cases hr : p.ref with
    | phi z =>
      rw [hr] at hc
      simp [PRef.coh] at hc
      subst hc
      exact .inl rfl
    | nilC => exact .inr (by simp)
    | lit => exact .inr (by simp)
    | out => exact .inr (by simp)
  · exact ⟨.inl hp, .inr hgn, .inl hp⟩

/-- The pair read along an edge of `blk` is read where that edge comes from,
and `blk` reaches the block it was read in. -/
theorem pos_step {prog : Prog} (hwf : prog.wf = true) {c blk k : Nat} {p : Alt} {g : SRef}
    {e : Edge} (hpos : Pos prog c p g)
    (hblk : blockOf p g = some blk) (hek : (prog.edges blk)[k]? = some e) :
    Pos prog e.pred (p.step prog blk k) (g.step prog blk k) ∧ prog.Reach blk c := by
  have hmem : e ∈ prog.edges blk := List.mem_of_getElem? hek
  obtain ⟨hlt, hU, hS, hC⟩ := prog.wf_edge hwf hmem
  obtain ⟨hp, hg, hone⟩ := blockOf_cases hblk hpos.coh
  have hreach : prog.Reach blk c := by
    rcases hone with h | h
    · have := hpos.placedP; rw [h] at this; exact (placedP_reach this).2
    · have := hpos.placedS; rw [h] at this; exact (placedS_reach this).2
  refine ⟨?_, hreach⟩
  rcases hp with hp | hpn <;> rcases hg with hg | hgn
  · have hu : prog.hasU blk = true := by
      have := hpos.placedP; rw [hp] at this; exact (placedP_reach this).1
    have hs : prog.hasS blk = true := by
      have := hpos.placedS; rw [hg] at this; exact (placedS_reach this).1
    rw [Alt.step_phi prog hp hek, SRef.step_phi prog hg hek]
    exact ⟨hlt, (hU hu).1, hS hs, hC hu hs, (hU hu).2⟩
  · have hu : prog.hasU blk = true := by
      have := hpos.placedP; rw [hp] at this; exact (placedP_reach this).1
    rw [Alt.step_phi prog hp hek, SRef.step_const prog hgn]
    exact ⟨hlt, (hU hu).1, SRef.placed_const hgn, PRef.coh_right _ hgn, (hU hu).2⟩
  · have hs : prog.hasS blk = true := by
      have := hpos.placedS; rw [hg] at this; exact (placedS_reach this).1
    rw [Alt.step_const prog hpn, SRef.step_phi prog hg hek]
    exact ⟨hlt, PRef.placed_const hpn, hS hs, PRef.coh_left _ hpn, hpos.dead⟩
  · exact absurd hone (by
      rintro (h | h)
      · exact hpn blk h
      · exact hgn blk h)

/-- A pair that holds where its edge comes from holds where it is read. -/
theorem sat_of_step {prog : Prog} (hwf : prog.wf = true) {c blk k : Nat} {p : Alt} {g : SRef}
    {e : Edge} (hpos : Pos prog c p g) (hcheck : p.check = .absent)
    (hblk : blockOf p g = some blk) (hek : (prog.edges blk)[k]? = some e)
    (hsat : Sat prog e.pred (p.step prog blk k) (g.step prog blk k)) : Sat prog c p g := by
  obtain ⟨-, hreach⟩ := pos_step hwf hpos hblk hek
  obtain ⟨path', hv', hh', hrep, hs⟩ := hsat
  have hv1 : Valid prog (⟨blk, k⟩ :: path') := .cons hv' ⟨e, hek, hh'.symm⟩
  obtain ⟨ext, hv2, hh2, hne⟩ := Prog.valid_extend hv1 (z := blk) rfl hreach
  obtain ⟨hp, hg, -⟩ := blockOf_cases hblk hpos.coh
  refine ⟨ext ++ ⟨blk, k⟩ :: path', hv2, hh2, ?_, ?_⟩
  · obtain ⟨v, hv, hrep⟩ := hrep
    refine ⟨v, ?_, hrep⟩
    rcases hp with hp | hpn
    · rw [Alt.step_phi prog hp hek] at hv
      unfold Alt.eval at hv ⊢
      simp only [hp, hcheck, bind_absent, evalP_append_avoid prog ext _ hne,
        evalP_visit prog path' hek] at hv ⊢
      exact hv
    · rw [Alt.step_const prog hpn] at hv
      unfold Alt.eval at hv ⊢
      rw [evalP_const prog (ext ++ ⟨blk, k⟩ :: path') path' hpn]
      exact hv
  · rcases hg with hg | hgn
    · rw [SRef.step_phi prog hg hek] at hs
      rw [hg, evalS_append_avoid prog ext _ hne, evalS_visit prog path' hek]
      exact hs
    · rw [SRef.step_const prog hgn] at hs
      rw [evalS_const prog (ext ++ ⟨blk, k⟩ :: path') path' hgn]
      exact hs

/-- The recursion of the rule is sound at every depth: a pair it reports
holds at the block it is read in. `seen` and `fuel` are any. -/
theorem pairGo_sound {prog : Prog} (hwf : prog.wf = true) :
    ∀ (fuel : Nat) (seen : List Key) (p : Alt) (g : SRef) (c : Nat),
      Pos prog c p g → (pairGo prog fuel seen p g).1 = true → Sat prog c p g := by
  intro fuel
  induction fuel with
  | zero => intro seen p g c _ h; simp [pairGo] at h
  | succ fuel ih =>
    intro seen p0 g c hpos h
    simp only [pairGo] at h
    rcases hs : p0.settle with ⟨p, nn⟩
    simp only [hs] at h
    by_cases hnn : nn = true
    · subst hnn
      simp at h
    have hnn' : nn = false := by simpa using hnn
    subst hnn'
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have hcheck : p.check = .absent := settle_absent hs
    have hposs : Pos prog c p g := hpos.settle hs
    have back : Sat prog c p g → Sat prog c p0 g := fun ⟨path, hv, hh, hr, hg⟩ =>
      ⟨path, hv, hh, settle_reported hs hpos.dead hr, hg⟩
    apply back
    rw [prog.pairBlock_coh hposs.coh] at h
    cases hb : blockOf p g with
    | none =>
      simp only [hb, Bool.and_eq_true] at h
      obtain ⟨hnpg, hnpp⟩ := blockOf_none hb
      obtain ⟨path, hv, hh⟩ := Prog.valid_to (prog.wf_reach hwf c hpos.lt)
      refine ⟨path, hv, hh, isBad_reported hcheck h.1 hnpp, ?_⟩
      rw [isBad_s h.2]
      cases path <;> simp [evalS]
    | some blk =>
      simp only [hb] at h
      by_cases hk : ((p.ref, g, p.flag) : Key) ∈ seen
      · simp [hk] at h
      · simp only [hk, ite_false] at h
        obtain ⟨k, hkm, s, hs'⟩ := edgeLoop_true _ prog blk p g _ _ h
        have hklt : k < (prog.edges blk).length := List.mem_range.mp hkm
        have hek : (prog.edges blk)[k]? = some (prog.edges blk)[k] :=
          List.getElem?_eq_getElem hklt
        obtain ⟨hpos', -⟩ := pos_step hwf hposs hb hek
        exact sat_of_step hwf hposs hcheck hb hek
          (ih s _ _ _ hpos' hs')

/-- **Soundness.** A report means that some run returns a nil pointer with
the bad constant as the second result. The graph is any graph that passes
`Prog.wf`, with loops and nests of any depth, and the run is as long as it
must be. -/
theorem Prog.reports_sound {prog : Prog} (hwf : prog.wf = true)
    (h : prog.reports = true) : ∃ path, prog.Returns path := by
  have hf := prog.wf_facts hwf
  obtain ⟨path, hv, hh, hr, hg⟩ :=
    pairGo_sound hwf prog.fuel [] { ref := prog.retP, check := prog.retCheck, flag := false }
      prog.retS prog.ret ⟨hf.retLt, hf.retP, hf.retS, hf.retCoh, hf.retDead⟩ h
  exact ⟨path, hv, hh, hr, hg⟩

end Molint.Pairing
