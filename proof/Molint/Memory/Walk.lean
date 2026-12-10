import Molint.Memory.Graph
import Molint.Memory.Trace

/-!
# What a load reads: the stores a walk finds are the last store of a run

`Prog.storesWalk` (Rule.lean) walks back from a load to the stores that reach
it, and the soundness of the rule needs that each store it finds is the last
store before the load on some run. This file says what the walk finds in
terms of the run's trace, and builds that run.

The trace of a run, from the latest event back, is read by `Prog.memU` and
`Prog.memS` (Run.lean) as the first store it meets. `Prog.evBefore b k` is the
trace of the events of block `b` before the `k`-th, and `Prog.tailOf path k`
is the trace that a run leaves behind the `k`-th event of its last block.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The trace of a block, split at an event -/

/-- The trace of the events of block `b` before the `k`-th, the latest first. -/
def Prog.evBefore (prog : Prog) (b k : Nat) : List TEv :=
  (((prog.events b).take k).mapIdx fun i e => e.toT b i).reverse

theorem Prog.evBefore_zero (prog : Prog) (b : Nat) : prog.evBefore b 0 = [] := by
  simp [Prog.evBefore]

theorem Prog.evBefore_succ (prog : Prog) (b k : Nat) :
    prog.evBefore b (k + 1) =
      match (prog.events b)[k]? with
      | some e => e.toT b k :: prog.evBefore b k
      | none => prog.evBefore b k := by
  unfold Prog.evBefore
  rw [List.take_add_one, List.mapIdx_append]
  cases h : (prog.events b)[k]? with
  | none => simp
  | some e =>
    have hk : k < (prog.events b).length := (List.getElem?_eq_some_iff.mp h).1
    have hl : ((prog.events b).take k).length = k := by simp [List.length_take]; omega
    simp [hl]

theorem Prog.evBefore_len (prog : Prog) (b : Nat) : prog.evBefore b (prog.len b) = prog.blockTrace b := by
  simp [Prog.evBefore, Prog.blockTrace, Prog.len]

theorem Prog.blockTrace_split (prog : Prog) (b i : Nat) :
    ∃ A, prog.blockTrace b = A ++ prog.evBefore b i := by
  unfold Prog.blockTrace Prog.evBefore
  generalize prog.events b = E
  refine ⟨((E.drop i).mapIdx fun j e => e.toT b (j + (E.take i).length)).reverse, ?_⟩
  conv => lhs; rw [← List.take_append_drop i E, List.mapIdx_append, List.reverse_append]

/-- The block's trace, split at an event. The events after it are the ones before it in the block. -/
theorem Prog.blockTrace_event (prog : Prog) {b i : Nat} {e : Event}
    (h : (prog.events b)[i]? = some e) :
    ∃ A, prog.blockTrace b = A ++ e.toT b i :: prog.evBefore b i ∧
      ∀ t ∈ A, (∀ x y, t = TEv.loadU x y → x = b ∧ i < y) ∧ (∀ x y, t = TEv.loadS x y → x = b ∧ i < y) := by
  have hk : i < (prog.events b).length := (List.getElem?_eq_some_iff.mp h).1
  have hget : (prog.events b)[i] = e := by simpa using (List.getElem?_eq_some_iff.mp h).2
  refine ⟨(((prog.events b).drop (i + 1)).mapIdx fun j e => e.toT b (j + 1 + i)).reverse, ?_, ?_⟩
  · unfold Prog.blockTrace Prog.evBefore
    have hsplit : prog.events b = (prog.events b).take i ++ e :: (prog.events b).drop (i + 1) := by
      rw [← hget, ← List.drop_eq_getElem_cons hk, List.take_append_drop]
    have hl : ((prog.events b).take i).length = i := by simp [List.length_take]; omega
    generalize prog.events b = E at hsplit hl
    conv => lhs; rw [hsplit, List.mapIdx_append, List.reverse_append]
    simp [hl, List.mapIdx_cons]
  · intro t ht
    rw [List.mem_reverse, List.mem_mapIdx] at ht
    obtain ⟨j, hj, rfl⟩ := ht
    constructor <;> intro x y hxy <;> cases hj' : (List.drop (i + 1) (prog.events b))[j] <;>
      simp [Event.toT, hj'] at hxy <;> omega

/-! ## The trace behind an event of a run's last block -/

/-- What a run leaves behind the `k`-th event of its last block. -/
def Prog.tailOf (prog : Prog) : List Visit → Nat → List TEv
  | [], k => prog.evBefore 0 k
  | v :: rest, k => prog.evBefore v.blk k ++ TEv.enter v.blk v.k :: prog.trace rest

theorem Prog.tailOf_len (prog : Prog) (path : List Visit) :
    prog.tailOf path (prog.len (here path)) = prog.trace path := by
  cases path with
  | nil => simp [Prog.tailOf, Prog.trace_nil, Prog.evBefore_len, here]
  | cons v rest => simp [Prog.tailOf, Prog.trace_cons, Prog.evBefore_len, here]

theorem Prog.trace_event (prog : Prog) {path : List Visit} {i : Nat} {e : Event}
    (h : (prog.events (here path))[i]? = some e) :
    ∃ A, prog.trace path = A ++ e.toT (here path) i :: prog.tailOf path i ∧
      ∀ t ∈ A, (∀ x y, t = TEv.loadU x y → x = here path ∧ i < y) ∧
        (∀ x y, t = TEv.loadS x y → x = here path ∧ i < y) := by
  cases path with
  | nil =>
    obtain ⟨A, hA, hA'⟩ := prog.blockTrace_event h
    exact ⟨A, by simpa [Prog.trace_nil, Prog.tailOf, here] using hA, by simpa [here] using hA'⟩
  | cons v rest =>
    obtain ⟨A, hA, hA'⟩ := prog.blockTrace_event h
    refine ⟨A, ?_, by simpa [here] using hA'⟩
    simp only [here] at h hA ⊢
    rw [Prog.trace_cons, hA]
    simp [Prog.tailOf]

/-! ## The last store of a block -/

/-- The trace event is a store into `v`. -/
def TEv.stores (v : Var) : TEv → Bool
  | .allocU => v == .u
  | .storeU _ _ => v == .u
  | .allocS _ => v == .s
  | .storeS _ => v == .s
  | _ => false

theorem Event.toT_stores (e : Event) (b i : Nat) (v : Var) : (e.toT b i).stores v = e.stores v := by
  cases e with
  | allocS z => cases z <;> cases v <;> simp [Event.toT, TEv.stores, Event.stores, Event.intoU, Event.intoS]
  | _ => cases v <;> simp [Event.toT, TEv.stores, Event.stores, Event.intoU, Event.intoS]

theorem Prog.lastStore_zero (prog : Prog) (v : Var) (b : Nat) : prog.lastStore v b 0 = none := by
  simp [Prog.lastStore]

theorem Prog.lastStore_succ (prog : Prog) (v : Var) (b k : Nat) :
    prog.lastStore v b (k + 1) = if prog.stores v ⟨b, k⟩ then some k else prog.lastStore v b k := by
  unfold Prog.lastStore
  rw [List.range_succ, List.reverse_append]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.find?_cons]
  cases prog.stores v ⟨b, k⟩ <;> simp

theorem Prog.stores_eq (prog : Prog) (v : Var) (b k : Nat) :
    prog.stores v ⟨b, k⟩ = match (prog.events b)[k]? with | some e => e.stores v | none => false := rfl

theorem Prog.lastStore_event (prog : Prog) (v : Var) {b k i : Nat} (h : prog.lastStore v b k = some i) :
    ∃ e, (prog.events b)[i]? = some e := by
  have := List.find?_some h
  rw [Prog.stores_eq] at this
  cases hi : (prog.events b)[i]? with
  | none => simp [hi] at this
  | some e => exact ⟨e, rfl⟩

/-- The first store in the trace of a block's events before the `k`-th is the last store there. -/
theorem Prog.find_evBefore (prog : Prog) (v : Var) (b : Nat) :
    ∀ k, (prog.evBefore b k).find? (TEv.stores v) =
      (prog.lastStore v b k).bind fun i => ((prog.events b)[i]?).map fun e => e.toT b i := by
  intro k
  induction k with
  | zero => simp [Prog.evBefore_zero, Prog.lastStore_zero]
  | succ k ih =>
    rw [Prog.evBefore_succ, Prog.lastStore_succ, Prog.stores_eq]
    cases h : (prog.events b)[k]? with
    | none => simpa using ih
    | some e =>
      by_cases hs : e.stores v = true
      · simp [Event.toT_stores, hs, h]
      · simp only [Bool.not_eq_true] at hs
        simp [Event.toT_stores, hs, ih]

/-! ## The stores a walk finds -/

/-- The store `d` reaches event `end_` of block `b` on a path with no store of `v` after it. -/
inductive Prog.Reads (prog : Prog) (v : Var) : Pos → Nat → Nat → Prop where
  | here {b end_ i : Nat} : prog.lastStore v b end_ = some i → Prog.Reads prog v ⟨b, i⟩ b end_
  | step {d : Pos} {b end_ p : Nat} : prog.lastStore v b end_ = none → p ∈ prog.preds b →
      Prog.Reads prog v d p (prog.len p) → Prog.Reads prog v d b end_

theorem Prog.storesWalk_reads (prog : Prog) (v : Var) :
    ∀ (f b end_ : Nat) (seen : List Nat) (out : List Pos), ∀ d ∈ (prog.storesWalk v f b end_ seen out).2,
      d ∈ out ∨ prog.Reads v d b end_ := by
  intro f
  induction f with
  | zero => intro b end_ seen out d hd; exact .inl (by simpa [Prog.storesWalk] using hd)
  | succ f ih =>
    intro b end_ seen out d hd
    simp only [Prog.storesWalk] at hd
    cases hl : prog.lastStore v b end_ with
    | some i =>
      simp only [hl, List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | rfl
      · exact .inl hd
      · exact .inr (.here hl)
    | none =>
      simp only [hl] at hd
      have key : ∀ (ps : List Nat) (acc : List Nat × List Pos), ∀ d ∈ (ps.foldl (fun (acc : List Nat × List Pos) p =>
          if p ∈ acc.1 then acc else prog.storesWalk v f p (prog.len p) (p :: acc.1) acc.2) acc).2,
          d ∈ acc.2 ∨ ∃ p ∈ ps, prog.Reads v d p (prog.len p) := by
        intro ps
        induction ps with
        | nil => intro acc d hd; exact .inl (by simpa using hd)
        | cons p ps ihp =>
          intro acc d hd
          simp only [List.foldl_cons] at hd
          rcases ihp _ d hd with h | ⟨q, hq, hr⟩
          · by_cases hp : p ∈ acc.1
            · simp only [hp, ite_true] at h
              exact .inl h
            · simp only [hp, ite_false] at h
              rcases ih p (prog.len p) (p :: acc.1) acc.2 d h with h | h
              · exact .inl h
              · exact .inr ⟨p, List.mem_cons_self .., h⟩
          · exact .inr ⟨q, List.mem_cons_of_mem _ hq, hr⟩
      rcases key _ _ d hd with h | ⟨p, hp, hr⟩
      · exact .inl (by simpa using h)
      · exact .inr (.step hl hp hr)

theorem Prog.storesReaching_reads (prog : Prog) (v : Var) {p d : Pos} (h : d ∈ prog.storesReaching v p) :
    prog.Reads v d p.blk p.idx := by
  unfold Prog.storesReaching Prog.storesBefore at h
  rcases prog.storesWalk_reads v _ _ _ _ _ d h with h | h
  · simp at h
  · exact h

/-- **A store a walk finds is the last store of a run.** The run stands in `b`, and
the first store of what it left behind the `end_`-th event of `b` is `d`. -/
theorem Prog.reads_run (prog : Prog) (v : Var)
    (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    (hreach : ∀ b, b < prog.n → ∃ ns, prog.Walk b ns) :
    ∀ {d : Pos} {b end_ : Nat}, prog.Reads v d b end_ → b < prog.n →
      ∃ path, Valid prog path ∧ here path = b ∧
        (prog.tailOf path end_).find? (TEv.stores v) =
          ((prog.events d.blk)[d.idx]?).map fun e => e.toT d.blk d.idx := by
  intro d b end_ h
  induction h with
  | @here b end_ i hl =>
    intro hb
    obtain ⟨ns, hns⟩ := hreach b hb
    obtain ⟨path, hv, hh⟩ := Prog.valid_to hns
    refine ⟨path, hv, hh, ?_⟩
    have hf := prog.find_evBefore v b end_
    rw [hl] at hf
    cases path with
    | nil =>
      simp only [here] at hh
      subst hh
      simpa [Prog.tailOf] using hf
    | cons w rest =>
      simp only [here] at hh
      subst hh
      obtain ⟨e, he⟩ := prog.lastStore_event v hl
      simp only [Prog.tailOf, List.find?_append, he, Option.bind_some, Option.map_some] at hf ⊢
      rw [hf]
      rfl
  | @step d b end_ p hl hp hr ih =>
    intro hb
    obtain ⟨path, hv, hh, hf⟩ := ih (hpred b p hp)
    have hmem : ∃ e ∈ prog.edges b, e.pred = p := List.mem_map.mp hp
    obtain ⟨e, he, hep⟩ := hmem
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp he
    refine ⟨⟨b, k⟩ :: path, .cons hv ⟨e, hk, by rw [hep, hh]⟩, rfl, ?_⟩
    have hfind := prog.find_evBefore v b end_
    rw [hl] at hfind
    simp only [Prog.tailOf, List.find?_append, hfind, Option.bind_none, Option.none_or]
    have hlen := Prog.tailOf_len prog path
    rw [hh] at hlen
    rw [hlen] at hf
    simpa [List.find?_cons, TEv.stores] using hf

/-! ## What a load reads -/

/-- A pointer reference that is a constant: no φ-node and no load. -/
def PRef.isConst : PRef → Bool
  | .nilC => true
  | .lit => true
  | .out => true
  | _ => false

def SRef.isConst : SRef → Bool
  | .bad => true
  | .good => true
  | .out => true
  | _ => false

def PRef.constVal : PRef → Option PV
  | .nilC => some .nilC
  | .lit => some .nonNil
  | .out => some .unknown
  | _ => none

def SRef.constVal : SRef → Option SV
  | .bad => some .bad
  | .good => some .good
  | .out => some .unknown
  | _ => none

theorem Prog.evalP_const (prog : Prog) {r : PRef} (h : r.isConst = true) (T : List TEv) :
    prog.evalP T r = r.constVal := by
  cases r <;> simp [PRef.isConst] at h <;> simp [Prog.evalP, PRef.constVal]

theorem Prog.evalS_const (prog : Prog) {r : SRef} (h : r.isConst = true) (T : List TEv) :
    prog.evalS T r = r.constVal := by
  cases r <;> simp [SRef.isConst] at h <;> simp [Prog.evalS, SRef.constVal]

/-- What a store brings, when it brings a constant. -/
def TEv.valU : TEv → Option PV
  | .allocU => some .nilC
  | .storeU op chk => op.constVal.bind chk.apply
  | _ => none

def TEv.valS : TEv → Option SV
  | .allocS true => some .bad
  | .allocS false => some .good
  | .storeS op => op.constVal
  | _ => none

/-- A trace event whose store brings a constant, or is no store. -/
def TEv.constOk : TEv → Bool
  | .storeU op _ => op.isConst
  | .storeS op => op.isConst
  | _ => true

/-- The first store in a trace is what the variable holds, when every store brings a constant. -/
theorem Prog.memU_of_find (prog : Prog) :
    ∀ (T : List TEv), (∀ t ∈ T, t.constOk = true) → ∀ {e : TEv}, T.find? (TEv.stores .u) = some e →
      prog.memU T = e.valU
  | [], _, _, h => by simp at h
  | t :: T, hc, e, h => by
    have ht := hc t (List.mem_cons_self ..)
    cases t with
    | allocU =>
      simp only [List.find?_cons, TEv.stores, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp [Prog.memU, TEv.valU]
    | storeU op chk =>
      simp only [List.find?_cons, TEv.stores, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [TEv.constOk] at ht
      simp [Prog.memU, TEv.valU, Prog.evalP_const prog ht]
    | allocS z =>
      simp only [List.find?_cons, TEv.stores, show (Var.u == Var.s) = false from rfl] at h
      simpa [Prog.memU] using Prog.memU_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | storeS op =>
      simp only [List.find?_cons, TEv.stores, show (Var.u == Var.s) = false from rfl] at h
      simpa [Prog.memU] using Prog.memU_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | enter b k =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memU] using Prog.memU_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | loadU b i =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memU] using Prog.memU_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | loadS b i =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memU] using Prog.memU_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)

theorem Prog.memS_of_find (prog : Prog) :
    ∀ (T : List TEv), (∀ t ∈ T, t.constOk = true) → ∀ {e : TEv}, T.find? (TEv.stores .s) = some e →
      prog.memS T = e.valS
  | [], _, _, h => by simp at h
  | t :: T, hc, e, h => by
    have ht := hc t (List.mem_cons_self ..)
    cases t with
    | allocS z =>
      simp only [List.find?_cons, TEv.stores, beq_self_eq_true, Option.some.injEq] at h
      subst h
      cases z <;> simp [Prog.memS, TEv.valS]
    | storeS op =>
      simp only [List.find?_cons, TEv.stores, beq_self_eq_true, Option.some.injEq] at h
      subst h
      simp only [TEv.constOk] at ht
      simp [Prog.memS, TEv.valS, Prog.evalS_const prog ht]
    | allocU =>
      simp only [List.find?_cons, TEv.stores, show (Var.s == Var.u) = false from rfl] at h
      simpa [Prog.memS] using Prog.memS_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | storeU op chk =>
      simp only [List.find?_cons, TEv.stores, show (Var.s == Var.u) = false from rfl] at h
      simpa [Prog.memS] using Prog.memS_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | enter b k =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memS] using Prog.memS_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | loadU b i =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memS] using Prog.memS_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)
    | loadS b i =>
      simp only [List.find?_cons, TEv.stores] at h
      simpa [Prog.memS] using Prog.memS_of_find prog T (fun t ht => hc t (List.mem_cons_of_mem _ ht)) (by simpa using h)

/-- A load reads past every event but itself. -/
theorem Prog.evalP_load_skip (prog : Prog) (b i : Nat) :
    ∀ (X T : List TEv), (∀ t ∈ X, t ≠ TEv.loadU b i) →
      prog.evalP (X ++ T) (.load b i) = prog.evalP T (.load b i)
  | [], _, _ => rfl
  | t :: X, T, h => by
    have ih := Prog.evalP_load_skip prog b i X T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | loadU x y =>
      have : ¬ (x = b ∧ y = i) := fun hxy => ht (by rw [hxy.1, hxy.2])
      simpa [Prog.evalP, this] using ih
    | _ => simpa [Prog.evalP] using ih

theorem Prog.evalS_load_skip (prog : Prog) (b i : Nat) :
    ∀ (X T : List TEv), (∀ t ∈ X, t ≠ TEv.loadS b i) →
      prog.evalS (X ++ T) (.load b i) = prog.evalS T (.load b i)
  | [], _, _ => rfl
  | t :: X, T, h => by
    have ih := Prog.evalS_load_skip prog b i X T (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have ht := h t (List.mem_cons_self ..)
    cases t with
    | loadS x y =>
      have : ¬ (x = b ∧ y = i) := fun hxy => ht (by rw [hxy.1, hxy.2])
      simpa [Prog.evalS, this] using ih
    | _ => simpa [Prog.evalS] using ih

/-- Every store of the program brings a constant. -/
def Prog.ConstOps (prog : Prog) : Prop :=
  ∀ (b i : Nat) (e : Event), (prog.events b)[i]? = some e → (e.toT b i).constOk = true

theorem Prog.trace_constOk (prog : Prog) (h : prog.ConstOps) :
    ∀ path : List Visit, ∀ t ∈ prog.trace path, t.constOk = true := by
  have hb : ∀ b, ∀ t ∈ prog.blockTrace b, t.constOk = true := by
    intro b t ht
    unfold Prog.blockTrace at ht
    rw [List.mem_reverse, List.mem_mapIdx] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    exact h b i _ (by simp [List.getElem?_eq_getElem hi])
  intro path
  induction path with
  | nil => intro t ht; exact hb 0 t ht
  | cons v rest ih =>
    intro t ht
    rw [Prog.trace_cons] at ht
    rcases List.mem_append.mp ht with ht | ht
    · exact hb _ t ht
    · rcases List.mem_cons.mp ht with rfl | ht
      · rfl
      · exact ih t ht

/-- Visits to blocks other than `b` leave no load of `b` in the trace. -/
theorem Prog.trace_append_avoid (prog : Prog) {b : Nat} :
    ∀ (ext rest : List Visit), (∀ w ∈ ext, w.blk ≠ b) →
      ∃ X, prog.trace (ext ++ rest) = X ++ prog.trace rest ∧
        ∀ t ∈ X, (∀ x y, t = TEv.loadU x y → x ≠ b) ∧ (∀ x y, t = TEv.loadS x y → x ≠ b)
  | [], rest, _ => ⟨[], rfl, by simp⟩
  | w :: ext, rest, h => by
    obtain ⟨X, hX, hX'⟩ := Prog.trace_append_avoid prog ext rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hw : w.blk ≠ b := h w (List.mem_cons_self ..)
    refine ⟨prog.blockTrace w.blk ++ TEv.enter w.blk w.k :: X, ?_, ?_⟩
    · simp [Prog.trace_cons, hX]
    · intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · unfold Prog.blockTrace at ht
        rw [List.mem_reverse, List.mem_mapIdx] at ht
        obtain ⟨j, hj, rfl⟩ := ht
        constructor <;> intro x y hxy <;> cases hj' : (prog.events w.blk)[j] <;>
          simp [Event.toT, hj'] at hxy <;> omega
      · rcases List.mem_cons.mp ht with rfl | ht
        · simp
        · exact hX' t ht

theorem Prog.reads_event (prog : Prog) (v : Var) :
    ∀ {d : Pos} {b end_ : Nat}, prog.Reads v d b end_ →
      ∃ e, (prog.events d.blk)[d.idx]? = some e ∧ e.stores v = true := by
  intro d b end_ h
  induction h with
  | @here b end_ i hl =>
    have := List.find?_some hl
    rw [Prog.stores_eq] at this
    cases hi : (prog.events b)[i]? with
    | none => simp [hi] at this
    | some e => exact ⟨e, rfl, by simpa [hi] using this⟩
  | step _ _ _ ih => exact ih

/-- **A load that a walk reads has a run.** `d` reaches the load at event `i` of `b` on a
walk, and the run that goes through `d` and the load, and on to the block `c` that `b`
dominates, reads the load as what `d` stores. -/
theorem Prog.run_of_load_u (prog : Prog) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    (hreach : ∀ b, b < prog.n → ∃ ns, prog.Walk b ns) (hc : prog.ConstOps) (hfu : prog.fu = true)
    {b i c : Nat} (hl : (prog.events b)[i]? = some .loadU) (hb : b < prog.n)
    (hdom : prog.Dom b c) {ns : List Nat} (hw : prog.Walk c ns) {d : Pos}
    (hd : prog.Reads .u d b i) :
    ∃ path, Valid prog path ∧ here path = c ∧
      prog.evalP (prog.trace path) (.load b i) =
        ((prog.events d.blk)[d.idx]?).bind fun e => (e.toT d.blk d.idx).valU := by
  obtain ⟨path0, hv0, hh0, hf⟩ := prog.reads_run .u hpred hreach hd hb
  obtain ⟨ev, hev, -⟩ := prog.reads_event .u hd
  obtain ⟨ext, hv, hh, hne⟩ := Prog.extend_avoid hdom hw hv0 hh0
  obtain ⟨X, hX, hX'⟩ := prog.trace_append_avoid (b := b) ext path0 hne
  obtain ⟨A, hA, hA'⟩ := prog.trace_event (path := path0) (i := i) (by rw [hh0]; exact hl)
  refine ⟨ext ++ path0, hv, hh, ?_⟩
  rw [hX, Prog.evalP_load_skip prog b i X _ (fun t ht h => by
    have := (hX' t ht).1 b i h
    exact this rfl)]
  rw [hA, hh0, Prog.evalP_load_skip prog b i A _ (fun t ht h => by
    have := (hA' t ht).1 b i h
    exact absurd this.2 (Nat.lt_irrefl _))]
  simp only [Event.toT, Prog.evalP, and_self, ite_true, hfu]
  rw [hev, Option.map_some] at hf
  have hT : ∀ t ∈ prog.tailOf path0 i, t.constOk = true := by
    intro t ht
    apply prog.trace_constOk hc path0 t
    rw [hA]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  rw [prog.memU_of_find _ hT hf, hev]
  rfl

end Molint.Memory
