import Molint.NilValue.Graph

/-!
# Soundness of the nil value rule, for every graph and every path

`Prog.reports prog` means that some run reaches the use with a bad value
that the rule reports: the constant, or a value from outside that passed a
check against it.

The proof follows the rule. A φ-node is a bad value when one of its edges
brings one, judged at that edge's own check. From a run that reaches the
block `q` the edge comes from, with the operand a reported bad value, a run that
reaches the use is `q`, then the φ-node's block entered by that edge, then
any walk to the use that does not enter the block again. The value of a
φ-node in a run is the operand of its block's latest visit, so that walk
changes nothing the φ-node reads.

What `Prog.wf` must give is each step of that argument: that the φ-node's
block reaches the use (so that a walk exists), that every block is reached
from the entry (so that a run exists to each edge), and that no `v == bad`
check is dead (so that the rule, which counts such a check as bad whatever
it checks, does not report where no run passes it).
-/

namespace Molint.NilValue

/-- The value of `v`, read at block `c` under the check `chk`, is a reported
bad value in some run that stands in `c`. -/
def Sat (prog : Prog) (c : Nat) (v : Val) (chk : Check) : Prop :=
  ∃ path, Valid prog path ∧ here path = c ∧
    ∃ w, (evalV prog path v).bind chk.apply = some w ∧ w.reportable = true

/-- What the rule needs of a value read at block `c`. -/
structure Pos (prog : Prog) (c : Nat) (v : Val) (chk : Check) : Prop where
  lt : c < prog.n
  placed : v.placed prog c = true
  dead : v.deadFree prog.badSet chk = true

/-- A check that is not `v != bad` leaves a value that is not good as it is,
or as a checked bad value. -/
theorem apply_maybeBad {c : Check} {w : PV} (hc : c ≠ .notBad) (hw : w ≠ .good) :
    ∃ w', c.apply w = some w' ∧ w' ≠ .good := by
  cases c <;> cases w <;> simp_all [Check.apply]

/-- A φ-node that may be bad takes, on a run to any block it reaches, a
value that is not good. -/
theorem mayBeBad_run {prog : Prog} (hwf : prog.wf = true) :
    ∀ (r id : Nat), id ∈ prog.mayBeBadSet r → ∀ ph, prog.phis[id]? = some ph → ∀ c,
      prog.Reach ph.blk c →
      ∃ path, Valid prog path ∧ here path = c ∧ ∃ w, evalV prog path (.phi id) = some w ∧ w ≠ .good := by
  have hf := prog.wf_facts hwf
  intro r
  induction r with
  | zero => intro id h; simp [Prog.mayBeBadSet] at h
  | succ r ih =>
    intro id hid ph hph c hc
    simp only [Prog.mayBeBadSet, Prog.mayBeBadStep, List.mem_filter, List.mem_range, hph,
      List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq] at hid
    obtain ⟨-, op, hop, hck, hval⟩ := hid
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hop
    have hphmem : ph ∈ prog.phis := List.mem_of_getElem? hph
    obtain ⟨q, hq, hplaced, -⟩ := Phi.wf_op (hf.phis ph hphmem) hk
    have hqlt : q < prog.n := hf.predsLt ph.blk q (by
      simp only [Prog.predsOf] at hq ⊢
      cases hb : prog.preds[ph.blk]? with
      | none => simp [hb] at hq
      | some ps =>
        simp only [hb, Option.getD_some] at hq ⊢
        exact List.mem_of_getElem? hq)
    -- a run to `q` where the operand is not good
    have hrun : ∃ path, Valid prog path ∧ here path = q ∧
        ∃ w0, evalV prog path op.val = some w0 ∧ w0 ≠ .good := by
      cases hv : op.val with
      | bad =>
        obtain ⟨path, hv', hh⟩ := Prog.valid_to (prog.wf_reach hwf q hqlt)
        exact ⟨path, hv', hh, .bad, by simp [evalV], by simp⟩
      | out =>
        obtain ⟨path, hv', hh⟩ := Prog.valid_to (prog.wf_reach hwf q hqlt)
        exact ⟨path, hv', hh, .unknown, by simp [evalV], by simp⟩
      | built => simp [hv] at hval
      | phi j =>
        simp only [hv, List.contains_iff_mem] at hval
        rw [hv] at hplaced
        obtain ⟨ph', hph', hreach⟩ := placed_reach hplaced
        obtain ⟨path, hv', hh, w0, hw0, hne⟩ := ih j hval ph' hph' q hreach
        exact ⟨path, hv', hh, w0, hw0, hne⟩
    obtain ⟨path', hv', hh', w0, hw0, hne⟩ := hrun
    have hv1 : Valid prog (⟨ph.blk, k⟩ :: path') :=
      .cons hv' (by show (prog.predsOf ph.blk)[k]? = some (here path'); rw [hh']; exact hq)
    obtain ⟨ext, hv2, hh2, hne2⟩ := Prog.valid_extend hv1 (z := ph.blk) rfl hc
    obtain ⟨w, hw, hwne⟩ := apply_maybeBad (c := op.check) hck hne
    refine ⟨ext ++ ⟨ph.blk, k⟩ :: path', hv2, hh2, w, ?_, hwne⟩
    rw [evalV_append_avoid prog hph ext _ hne2, evalV_visit prog path' hph hk, hw0]
    exact hw

/-- A value that may be bad, and is placed where it is read, is not good in
some run that stands there. -/
theorem Val.mayBeBad_run {prog : Prog} (hwf : prog.wf = true) {v : Val} {c : Nat}
    (hm : v.mayBeBad prog.badSet = true) (hp : v.placed prog c = true) (hc : c < prog.n) :
    ∃ path, Valid prog path ∧ here path = c ∧ ∃ w, evalV prog path v = some w ∧ w ≠ .good := by
  cases v with
  | bad =>
    obtain ⟨path, hv, hh⟩ := Prog.valid_to (prog.wf_reach hwf c hc)
    exact ⟨path, hv, hh, .bad, by simp [evalV], by simp⟩
  | out =>
    obtain ⟨path, hv, hh⟩ := Prog.valid_to (prog.wf_reach hwf c hc)
    exact ⟨path, hv, hh, .unknown, by simp [evalV], by simp⟩
  | built => simp [Val.mayBeBad] at hm
  | phi j =>
    simp only [Val.mayBeBad, Prog.badSet, List.contains_iff_mem] at hm
    obtain ⟨ph, hph, hreach⟩ := placed_reach hp
    exact Molint.NilValue.mayBeBad_run hwf _ j hm ph hph c hreach

theorem bind_absent (o : Option PV) : o.bind Check.absent.apply = o := by
  cases o <;> simp [Check.apply]

/-- Passing a run through the check `v == bad` on a value that is not good
leaves a reported bad value. -/
theorem isBad_reportable {w : PV} (hw : w ≠ .good) :
    ∃ w', Check.isBad.apply w = some w' ∧ w'.reportable = true := by
  cases w <;> simp_all [Check.apply, PV.reportable]

/-- The recursion of the rule is sound at every depth: a value it reports
holds at the block it is read in. `vis` and `fuel` are any. -/
theorem isBadGo_sound {prog : Prog} (hwf : prog.wf = true) :
    ∀ (fuel : Nat) (vis : List Nat) (c : Nat) (v : Val) (chk : Check),
      Pos prog c v chk → prog.isBadGo fuel vis v chk = true → Sat prog c v chk := by
  have hf := prog.wf_facts hwf
  intro fuel
  induction fuel with
  | zero => intro vis c v chk _ h; simp [Prog.isBadGo] at h
  | succ fuel ih =>
    intro vis c v chk hpos h
    cases chk with
    | notBad => simp [Prog.isBadGo] at h
    | isBad =>
      have hdead : v.mayBeBad prog.badSet = true := by simpa [Val.deadFree] using hpos.dead
      obtain ⟨path, hv, hh, w, hw, hne⟩ := Val.mayBeBad_run hwf hdead hpos.placed hpos.lt
      obtain ⟨w', hw', hrep⟩ := isBad_reportable hne
      exact ⟨path, hv, hh, w', by simp [hw, hw'], hrep⟩
    | absent =>
      cases v with
      | bad =>
        obtain ⟨path, hv, hh⟩ := Prog.valid_to (prog.wf_reach hwf c hpos.lt)
        exact ⟨path, hv, hh, .bad, by simp [evalV, Check.apply], rfl⟩
      | built => simp [Prog.isBadGo] at h
      | out => simp [Prog.isBadGo] at h
      | phi id =>
        simp only [Prog.isBadGo] at h
        by_cases hid : id ∈ vis
        · simp [hid] at h
        · simp only [hid, ite_false] at h
          cases hph : prog.phis[id]? with
          | none => simp [hph] at h
          | some ph =>
            simp only [hph, List.any_eq_true] at h
            obtain ⟨op, hop, hop'⟩ := h
            obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hop
            have hphmem : ph ∈ prog.phis := List.mem_of_getElem? hph
            obtain ⟨q, hq, hplaced, hdead⟩ := Phi.wf_op (hf.phis ph hphmem) hk
            have hqlt : q < prog.n := hf.predsLt ph.blk q (by
              simp only [Prog.predsOf] at hq ⊢
              cases hb : prog.preds[ph.blk]? with
              | none => simp [hb] at hq
              | some ps =>
                simp only [hb, Option.getD_some] at hq ⊢
                exact List.mem_of_getElem? hq)
            obtain ⟨path', hv', hh', w, hw, hrep⟩ :=
              ih (id :: vis) q op.val op.check ⟨hqlt, hplaced, hdead⟩ hop'
            have hv1 : Valid prog (⟨ph.blk, k⟩ :: path') :=
              .cons hv' (by show (prog.predsOf ph.blk)[k]? = some (here path'); rw [hh']; exact hq)
            have hreach : prog.Reach ph.blk c := by
              obtain ⟨ph', hph', hr⟩ := placed_reach hpos.placed
              rw [hph] at hph'
              cases hph'
              exact hr
            obtain ⟨ext, hv2, hh2, hne2⟩ := Prog.valid_extend hv1 (z := ph.blk) rfl hreach
            refine ⟨ext ++ ⟨ph.blk, k⟩ :: path', hv2, hh2, w, ?_, hrep⟩
            rw [evalV_append_avoid prog hph ext _ hne2, evalV_visit prog path' hph hk]
            simpa [Check.apply, bind_absent] using hw

/-- **Soundness.** A report means that some run reaches the use with a bad
value that the rule reports: the constant, or a value from outside that
passed a check against it. The graph is any graph that passes `Prog.wf`, with loops and nests
of any depth, and the run is as long as it must be. -/
theorem Prog.reports_sound {prog : Prog} (hwf : prog.wf = true)
    (h : prog.reports = true) : ∃ path, prog.Returns path := by
  have hf := prog.wf_facts hwf
  obtain ⟨path, hv, hh, w, hw, hrep⟩ :=
    isBadGo_sound hwf prog.fuel [] prog.ret prog.retV prog.retCheck
      ⟨hf.retLt, hf.retPlaced, hf.retDead⟩ h
  exact ⟨path, hv, hh, w, hw, hrep⟩

end Molint.NilValue
