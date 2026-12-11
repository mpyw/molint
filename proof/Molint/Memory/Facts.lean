import Molint.Memory.Walk

/-!
# What `Prog.wf` gives, one fact at a time

`Prog.wf` is a conjunction of `Bool` clauses over lists of blocks and events.
A proof reads it as `Prog.WfFacts`, a structure of propositions about walks,
dominators and events, and as `PRef.Placed`, where a value read at a block is
a φ-node or a load in a block that dominates it.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- A pointer operand read at block `c` is placed: a φ-node of a block that
dominates `c`, or a load, at a load event, in a block that dominates `c`. -/
def PRef.Placed (prog : Prog) (c : Nat) : PRef → Prop
  | .phi z => prog.hasU z = true ∧ prog.Dom z c
  | .load b i => prog.eventAt ⟨b, i⟩ = some .loadU ∧ prog.Dom b c
  | _ => True

def SRef.Placed (prog : Prog) (c : Nat) : SRef → Prop
  | .phi z => prog.hasS z = true ∧ prog.Dom z c
  | .load b i => prog.eventAt ⟨b, i⟩ = some .loadS ∧ prog.Dom b c
  | _ => True

/-- What `Prog.wf` says, as propositions. -/
structure Prog.WfFacts (prog : Prog) : Prop where
  pos : 0 < prog.n
  retLt : prog.ret < prog.n
  predLt : ∀ b, ∀ p ∈ prog.preds b, p < prog.n
  reach : ∀ b, b < prog.n → ∃ ns, prog.Walk b ns
  entryU : prog.hasU 0 = false
  entryS : prog.hasS 0 = false
  entryEdges : prog.edges 0 = []
  edgeU : ∀ b, prog.hasU b = true → ∀ e ∈ prog.edges b,
    e.uop.Placed prog e.pred ∧ e.uop.deadFree e.ucheck = true ∧ e.uop.isLoad = false
  edgeS : ∀ b, prog.hasS b = true → ∀ e ∈ prog.edges b, e.sop.Placed prog e.pred ∧ e.sop.isLoad = false
  edgeCoh : ∀ b, prog.hasU b = true → prog.hasS b = true → ∀ e ∈ prog.edges b, e.uop.coh e.sop = true
  retU : prog.retP.Placed prog prog.ret ∧ prog.retP.deadFree prog.retCheck = true
  retS : prog.retS.Placed prog prog.ret
  retCoh : prog.retP.coh prog.retS = true
  consts : prog.ConstOps
  storeDead : ∀ (b i : Nat) (op : PRef) (chk : Check), (prog.events b)[i]? = some (Event.storeU op chk) → op.deadFree chk = true
  noAlloc : ∀ (b i : Nat) (e : Event), (prog.events b)[i]? = some e → b ≠ 0 →
    e ≠ Event.allocU ∧ ∀ z, e ≠ Event.allocS z
  chain : ∀ r, r ∈ prog.chainedPhis → ∀ s, s < prog.n → prog.hasStore s = true → s ≠ 0 → s ≠ r →
    ¬ prog.Reach s r


/-! ## Blocks that are not there -/

theorem Prog.blocks_ge {prog : Prog} {b : Nat} (h : prog.n ≤ b) : prog.blocks[b]? = none := by
  simp [Prog.n] at h
  exact List.getElem?_eq_none h

theorem Prog.edges_ge {prog : Prog} {b : Nat} (h : prog.n ≤ b) : prog.edges b = [] := by
  simp [Prog.edges, Prog.blocks_ge h]

theorem Prog.events_ge {prog : Prog} {b : Nat} (h : prog.n ≤ b) : prog.events b = [] := by
  simp [Prog.events, Prog.blocks_ge h]

theorem Prog.hasU_lt {prog : Prog} {b : Nat} (h : prog.hasU b = true) : b < prog.n := by
  refine Classical.byContradiction fun hb => ?_
  simp [Prog.hasU, Prog.blocks_ge (Nat.not_lt.mp hb)] at h

theorem Prog.hasS_lt {prog : Prog} {b : Nat} (h : prog.hasS b = true) : b < prog.n := by
  refine Classical.byContradiction fun hb => ?_
  simp [Prog.hasS, Prog.blocks_ge (Nat.not_lt.mp hb)] at h

theorem Prog.events_lt {prog : Prog} {b i : Nat} {e : Event} (h : (prog.events b)[i]? = some e) :
    b < prog.n := by
  refine Classical.byContradiction fun hb => ?_
  simp [Prog.events_ge (Nat.not_lt.mp hb)] at h

theorem Prog.hasStore_lt {prog : Prog} {b : Nat} (h : prog.hasStore b = true) : b < prog.n := by
  refine Classical.byContradiction fun hb => ?_
  simp [Prog.hasStore, Prog.events_ge (Nat.not_lt.mp hb)] at h

/-! ## From the clauses to the facts -/

theorem PRef.placed_of {prog : Prog} (hn : 0 < prog.n) {b0 j : Nat} {r : PRef}
    (h : r.placedAt prog b0 j = true) : r.Placed prog b0 := by
  cases r with
  | phi z =>
    simp only [PRef.placedAt, Bool.and_eq_true] at h
    exact ⟨h.1, (prog.dominates_iff hn z b0).mp h.2⟩
  | load b i =>
    simp only [PRef.placedAt, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, (prog.dominates_iff hn b b0).mp h.1.2⟩
  | _ => trivial

theorem SRef.placed_of {prog : Prog} (hn : 0 < prog.n) {b0 j : Nat} {r : SRef}
    (h : r.placedAt prog b0 j = true) : r.Placed prog b0 := by
  cases r with
  | phi z =>
    simp only [SRef.placedAt, Bool.and_eq_true] at h
    exact ⟨h.1, (prog.dominates_iff hn z b0).mp h.2⟩
  | load b i =>
    simp only [SRef.placedAt, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1.1, (prog.dominates_iff hn b b0).mp h.1.2⟩
  | _ => trivial


theorem Prog.constOps_of {prog : Prog} (h : prog.constOpsOk = true) : prog.ConstOps := by
  intro b i e he
  simp only [Prog.constOpsOk, List.all_eq_true] at h
  have hb : prog.blocks[b]? ≠ none := by
    intro hn
    simp [Prog.events, hn] at he
  obtain ⟨blk, hblk⟩ := Option.ne_none_iff_exists'.mp hb
  have hmem : blk ∈ prog.blocks := List.mem_of_getElem? hblk
  have he' : (prog.events b)[i]? = blk.events[i]? := by simp [Prog.events, hblk]
  rw [he'] at he
  have := h blk hmem e (List.mem_of_getElem? he)
  cases e <;> simp_all [Event.constOk, Event.toT, TEv.constOk]

theorem Prog.noAllocU {prog : Prog} (h : prog.allocOk .u = true) {b i : Nat} {e : Event}
    (he : (prog.events b)[i]? = some e) (hb : b ≠ 0) : e ≠ Event.allocU := by
  rintro rfl
  have hlt := prog.events_lt he
  simp only [Prog.allocOk, Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true, List.mem_range,
    Bool.not_eq_true', beq_iff_eq, Bool.eq_false_iff] at h
  rcases h with h | ⟨-, h⟩
  · have hmem : (prog.events b) ≠ [] := by
      intro h0; simp [h0] at he
    have hblk : prog.blocks[b]? ≠ none := by
      intro hn; simp [Prog.events, hn] at hmem
    obtain ⟨blk, hblk⟩ := Option.ne_none_iff_exists'.mp hblk
    have := h blk (List.mem_of_getElem? hblk)
    have hev : (prog.events b)[i]? = blk.events[i]? := by simp [Prog.events, hblk]
    rw [hev] at he
    apply this
    simp only [List.any_eq_true]
    exact ⟨_, List.mem_of_getElem? he, by simp [Event.stores, Event.intoU]⟩
  · have := h b hlt
    rcases this with h0 | h0
    · exact hb h0
    · apply h0
      simp only [List.any_eq_true]
      exact ⟨_, List.mem_of_getElem? he, by rfl⟩

theorem Prog.noAllocS {prog : Prog} (h : prog.allocOk .s = true) {b i : Nat} {e : Event} {z : Bool}
    (he : (prog.events b)[i]? = some e) (hb : b ≠ 0) : e ≠ Event.allocS z := by
  rintro rfl
  have hlt := prog.events_lt he
  simp only [Prog.allocOk, Bool.or_eq_true, List.all_eq_true, Bool.and_eq_true, List.mem_range,
    Bool.not_eq_true', beq_iff_eq, Bool.eq_false_iff] at h
  rcases h with h | ⟨-, h⟩
  · have hmem : (prog.events b) ≠ [] := by
      intro h0; simp [h0] at he
    have hblk : prog.blocks[b]? ≠ none := by
      intro hn; simp [Prog.events, hn] at hmem
    obtain ⟨blk, hblk⟩ := Option.ne_none_iff_exists'.mp hblk
    have := h blk (List.mem_of_getElem? hblk)
    have hev : (prog.events b)[i]? = blk.events[i]? := by simp [Prog.events, hblk]
    rw [hev] at he
    apply this
    simp only [List.any_eq_true]
    refine ⟨_, List.mem_of_getElem? he, ?_⟩
    cases z <;> simp [Event.stores, Event.intoS]
  · have := h b hlt
    rcases this with h0 | h0
    · exact hb h0
    · apply h0
      simp only [List.any_eq_true]
      exact ⟨_, List.mem_of_getElem? he, by rfl⟩

theorem Prog.wf_facts (prog : Prog) (h : prog.wf = true) : prog.WfFacts := by
  simp only [Prog.wf, Prog.wfParts, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  obtain ⟨hshape, hplaced, halloc, hcoh, hdead, hload, hchain, hconst⟩ := h
  simp only [Prog.shapeOk, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_iff,
    List.all_eq_true, List.mem_range, and_assoc] at hshape
  obtain ⟨hpos, hret, he0, hu0, hs0, hreach, hpreds⟩ := hshape
  simp only [Prog.placedOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', and_assoc] at hplaced
  simp only [Prog.deadOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hdead
  simp only [Prog.cohOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hcoh
  simp only [Prog.loadOperandOk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hload
  obtain ⟨hplE, hplP, hplS⟩ := hplaced
  obtain ⟨hdR, hdB⟩ := hdead
  obtain ⟨hcR, hcB⟩ := hcoh
  refine ⟨hpos, hret, ?_, ?_, hu0, hs0, he0, ?_, ?_, ?_, ⟨PRef.placed_of hpos hplP, hdR⟩,
    SRef.placed_of hpos hplS, hcR, Prog.constOps_of hconst, ?_, ?_, ?_⟩
  · intro b p hp
    simp only [Prog.preds, List.mem_map] at hp
    obtain ⟨e, he, rfl⟩ := hp
    by_cases hb : b < prog.n
    · exact hpreds b hb e he
    · rw [prog.edges_ge (Nat.not_lt.mp hb)] at he; simp at he
  · intro b hb
    have h0 := hreach b hb
    simp only [Prog.reaches, List.contains_iff_mem] at h0
    obtain ⟨ns, hw, -⟩ := Prog.reachFrom_walk prog none _ b h0
    exact ⟨ns, hw⟩
  · intro b hU e he
    have hb := Prog.hasU_lt hU
    obtain ⟨hp, -⟩ := hplE b hb
    have hp' := (hp e he).1
    have hd := ((hdB b hb).1 e he)
    have hl := ((hload b hb).1 e he).1
    simp only [hU, Bool.true_eq_false, false_or] at hp' hd hl
    exact ⟨PRef.placed_of hpos hp', hd, hl⟩
  · intro b hS e he
    have hb := Prog.hasS_lt hS
    obtain ⟨hp, -⟩ := hplE b hb
    have hp' := (hp e he).2
    have hl := ((hload b hb).1 e he).2
    simp only [hS, Bool.true_eq_false, false_or] at hp' hl
    exact ⟨SRef.placed_of hpos hp', hl⟩
  · intro b hU hS e he
    have hb := Prog.hasU_lt hU
    have := hcB b hb e he
    simp only [hU, hS, Bool.and_self, Bool.true_eq_false, false_or] at this
    exact this
  · intro b i op chk he
    have hb := prog.events_lt he
    have := (hdB b hb).2 _ (List.mem_of_getElem? he)
    simpa using this
  · intro b i e he hb
    exact ⟨prog.noAllocU halloc.1 he hb, fun z => prog.noAllocS halloc.2 he hb⟩
  · intro r hr s hs hst h0 hr' hreach'
    simp only [Prog.phiAfterStoreOk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      beq_iff_eq] at hchain
    have := hchain r hr s hs
    rcases this with ((h1 | h1) | h1) | h1
    · rw [hst] at h1; exact absurd h1 (by simp)
    · exact h0 h1
    · exact hr' h1
    · rw [prog.reaches_of_reach hs hreach'] at h1; exact absurd h1 (by simp)

end Molint.Memory
