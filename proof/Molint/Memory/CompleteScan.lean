import Molint.Memory.CompleteDefs

/-!
# The walk of `pairStores` finds every pair of stores a path reads

`Prog.walkFrom` (Rule.lean) is a depth-first search over the states of a walk back from the
later load (`WState`), with a set of the states entered and a fuel of `Prog.walkFuel`.
`Prog.Found` (TwoLoadWalk.lean) is the path it follows with no set and no fuel. This is the
converse of `Prog.walkFrom_found`: the set prunes no path, and the fuel is enough.

`judge` is a function of the pair of stores alone, as it is where the stores are constants
(`jv` in CompleteDefs.lean): it leaves the set of pairs `ks` as it is, and says the same of a pair
whenever it is asked.

The proof has three parts. A walk enters only states of a finite universe (`sc_univ`), each at
most once, so the fuel never runs out (`sc_bound`). A walk that returns false leaves a set in
which it is done with every state it entered (`sc_Done`, `sc_walk`). A path from a state the
walk is done with reaches no pair the judge says true of (`sc_not_found`).
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The states a walk can enter -/

/-- A block with an event is a block of the program. -/
theorem sc_blk_lt {prog : Prog} {b i : Nat} (h : i < prog.len b) : b < prog.n := by
  unfold Prog.len Prog.events at h
  unfold Prog.n
  cases hb : prog.blocks[b]? with
  | none => simp [hb] at h
  | some blk => exact (List.getElem?_eq_some_iff.mp hb).1

/-- A store is an event of the program. -/
theorem sc_stores_lt {prog : Prog} {v : Var} {x : Pos} (h : prog.stores v x = true) :
    x.idx < prog.len x.blk := by
  unfold Prog.stores Prog.eventAt at h
  unfold Prog.len
  cases he : (prog.events x.blk)[x.idx]? with
  | none => simp [he] at h
  | some e => exact (List.getElem?_eq_some_iff.mp he).1

/-- The stores a state holds are events of the program. -/
def sc_Held (prog : Prog) (s : WState) : Prop :=
  (∀ x, s.ld = some x → x.idx < prog.len x.blk) ∧ (∀ x, s.ed = some x → x.idx < prog.len x.blk)

/-- A state the walk can enter: its block is a block of the program, and the stores it holds are
events of the program. -/
def sc_Ok (prog : Prog) (s : WState) : Prop := s.b < prog.n ∧ sc_Held prog s

/-- The scan of a block holds only stores that are events of the program. -/
theorem sc_scan_held (prog : Prog) (la ea : Var) (el : Pos) (b : Nat) :
    ∀ (i : Nat) (s : WState), sc_Held prog s → sc_Held prog (prog.scanState la ea el b s i)
  | 0, _, h => h
  | i + 1, s, h => by
    unfold Prog.scanState
    split
    · exact h
    · split
      · exact sc_scan_held prog la ea el b i _ h
      · apply sc_scan_held prog la ea el b i
        by_cases c1 : (s.ld.isNone && prog.stores la ⟨b, i⟩) = true
        · simp only [c1, ↓reduceIte]
          simp only [Bool.and_eq_true] at c1
          split
          · rename_i c2
            simp only [Bool.and_eq_true] at c2
            exact ⟨fun x hx => by cases hx; exact sc_stores_lt c1.2,
              fun x hx => by cases hx; exact sc_stores_lt c2.2⟩
          · exact ⟨fun x hx => by cases hx; exact sc_stores_lt c1.2, h.2⟩
        · simp only [c1, Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i c2
            simp only [Bool.and_eq_true] at c2
            exact ⟨h.1, fun x hx => by cases hx; exact sc_stores_lt c2.2⟩
          · exact h

/-- The positions of the events of the program. -/
def sc_poss (prog : Prog) : List Pos :=
  (List.range prog.n).flatMap fun b => (List.range (prog.len b)).map fun i => ⟨b, i⟩

/-- What a state can hold as a store: none, or an event of the program. -/
def sc_opts (prog : Prog) : List (Option Pos) := none :: (sc_poss prog).map some

/-- The states a walk can enter. -/
def sc_univ (prog : Prog) : List WState :=
  (List.range prog.n).flatMap fun b => (sc_opts prog).flatMap fun ld => (sc_opts prog).flatMap fun ed =>
    [⟨b, ld, ed, false⟩, ⟨b, ld, ed, true⟩]

/-- How many states a walk can enter. -/
def sc_N (prog : Prog) : Nat := 2 * prog.n * (prog.size + 1) * (prog.size + 1)

theorem sc_length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), sc_length_flatMap_const f c l (fun y hy => h y (by simp [hy]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- There are as many positions of events as events. -/
theorem sc_poss_length (prog : Prog) : (sc_poss prog).length = prog.size := by
  have hmap : (List.range prog.n).map prog.len = prog.blocks.map fun blk => blk.events.length := by
    apply List.ext_getElem
    · simp [Prog.n]
    · intro i _ h2
      have h3 : i < prog.blocks.length := by simpa using h2
      simp only [List.getElem_map, List.getElem_range, Prog.len, Prog.events]
      rw [List.getElem?_eq_getElem h3]
  unfold sc_poss Prog.size
  rw [List.length_flatMap, ← hmap]
  simp

theorem sc_univ_length (prog : Prog) : (sc_univ prog).length = sc_N prog := by
  have ho : (sc_opts prog).length = prog.size + 1 := by
    simp [sc_opts, sc_poss_length]
  have hin : ∀ ld : Option Pos, ((sc_opts prog).flatMap fun ed =>
      ([⟨0, ld, ed, false⟩, ⟨0, ld, ed, true⟩] : List WState)).length = (prog.size + 1) * 2 := by
    intro ld
    rw [sc_length_flatMap_const _ 2 _ (fun _ _ => rfl), ho]
  unfold sc_univ sc_N
  rw [sc_length_flatMap_const _ ((prog.size + 1) * ((prog.size + 1) * 2)) _ ?_]
  · simp only [List.length_range]
    simp only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]
  · intro b _
    rw [sc_length_flatMap_const _ ((prog.size + 1) * 2) _ ?_, ho]
    intro ld _
    rw [sc_length_flatMap_const _ 2 _ (fun _ _ => rfl), ho]

theorem sc_mem_opts {prog : Prog} {o : Option Pos} (h : ∀ x, o = some x → x.idx < prog.len x.blk) :
    o ∈ sc_opts prog := by
  cases o with
  | none => exact List.mem_cons_self ..
  | some x =>
    have hx := h x rfl
    apply List.mem_cons_of_mem
    simp only [sc_poss, List.mem_map, List.mem_flatMap, List.mem_range]
    exact ⟨x, ⟨x.blk, sc_blk_lt hx, x.idx, hx, rfl⟩, rfl⟩

theorem sc_mem_univ {prog : Prog} {s : WState} (h : sc_Ok prog s) : s ∈ sc_univ prog := by
  obtain ⟨b, ld, ed, ps⟩ := s
  obtain ⟨hb, hl, he⟩ := h
  simp only [sc_univ, List.mem_flatMap, List.mem_range]
  refine ⟨b, hb, ld, sc_mem_opts hl, ed, sc_mem_opts he, ?_⟩
  cases ps <;> simp

/-- **A walk enters at most `sc_N` distinct states.** -/
theorem sc_bound (prog : Prog) {ws : List WState} (hnd : ws.Nodup) (hok : ∀ m ∈ ws, sc_Ok prog m) :
    ws.length ≤ sc_N prog := by
  have := hnd.length_le_of_subset (fun m hm => sc_mem_univ (hok m hm))
  rw [sc_univ_length] at this
  exact this

/-! ## A path from a state the walk is done with -/

/-- The walk is done with state `s`, entered before event `end_`, given the set `W` of states
entered: the scan of `s.b` finds a pair that `Jb` says false of, or it finds no pair and each state
it goes on to is in `W`. -/
def sc_Done (prog : Prog) (la ea : Var) (el : Pos) (Jb : Pos → Pos → Bool)
    (W : List WState) (s : WState) (end_ : Nat) : Prop :=
  (∀ ld ed, (prog.scanState la ea el s.b s end_).ld = some ld →
      (prog.scanState la ea el s.b s end_).ed = some ed → Jb ld ed = false) ∧
    ((prog.scanState la ea el s.b s end_).ld = none ∨ (prog.scanState la ea el s.b s end_).ed = none →
      ∀ p ∈ prog.preds s.b, { prog.scanState la ea el s.b s end_ with b := p } ∈ W)

theorem sc_done_mono {prog : Prog} {la ea : Var} {el : Pos} {Jb : Pos → Pos → Bool}
    {W W' : List WState} (hW : ∀ m ∈ W, m ∈ W') {s : WState} {end_ : Nat}
    (h : sc_Done prog la ea el Jb W s end_) : sc_Done prog la ea el Jb W' s end_ :=
  ⟨h.1, fun hn p hp => hW _ (h.2 hn p hp)⟩

/-- A scan from a state that holds both stores leaves it as it is. -/
theorem sc_scan_full (prog : Prog) (la ea : Var) (el : Pos) (b : Nat) {s : WState} {x y : Pos}
    (hx : s.ld = some x) (hy : s.ed = some y) : ∀ i, prog.scanState la ea el b s i = s
  | 0 => rfl
  | i + 1 => by simp [Prog.scanState, hx, hy]

/-- A path from a state that holds both stores reads them. -/
theorem sc_found_full (prog : Prog) (la ea : Var) (el : Pos) {ld ed : Pos} {s : WState} {end_ : Nat}
    (h : prog.Found la ea el ld ed s end_) :
    ∀ {x y : Pos}, s.ld = some x → s.ed = some y → ld = x ∧ ed = y := by
  induction h with
  | here h1 h2 =>
    intro x y hx hy
    rw [sc_scan_full prog la ea el _ hx hy, hx] at h1
    rw [sc_scan_full prog la ea el _ hx hy, hy] at h2
    exact ⟨(Option.some.inj h1).symm, (Option.some.inj h2).symm⟩
  | @step s end_ p _ _ ih =>
    intro x y hx hy
    have := sc_scan_full prog la ea el s.b hx hy end_
    rw [this] at ih
    exact ih hx hy

/-- **A path from a state the walk is done with reaches no pair the judge says true of**, when the
walk is done with every state in `W`. -/
theorem sc_not_found (prog : Prog) (la ea : Var) (el : Pos) (Jb : Pos → Pos → Bool) {W : List WState}
    (hW : ∀ m ∈ W, sc_Done prog la ea el Jb W m (prog.len m.b)) {ld ed : Pos} {s : WState}
    {end_ : Nat} (h : prog.Found la ea el ld ed s end_) (hj : Jb ld ed = true) :
    sc_Done prog la ea el Jb W s end_ → False := by
  induction h with
  | here h1 h2 =>
    intro hd
    rw [hd.1 _ _ h1 h2] at hj
    cases hj
  | @step s end_ p hp hfd ih =>
    intro hd
    cases hl : (prog.scanState la ea el s.b s end_).ld with
    | none => exact ih (hW _ (hd.2 (.inl hl) p hp))
    | some x =>
      cases he : (prog.scanState la ea el s.b s end_).ed with
      | none => exact ih (hW _ (hd.2 (.inr he) p hp))
      | some y =>
        obtain ⟨rfl, rfl⟩ := sc_found_full prog la ea el hfd hl he
        rw [hd.1 _ _ hl he] at hj
        cases hj

/-! ## The walk -/

/-- What a walk that returns false leaves: the set `ws'` is `ws` with the states it entered in
front, the states are distinct and can be entered, and the walk is done with each new one. -/
def sc_Post (prog : Prog) (la ea : Var) (el : Pos) (Jb : Pos → Pos → Bool)
    (ws ws' : List WState) : Prop :=
  (∃ l, ws' = l ++ ws) ∧ ws'.Nodup ∧ (∀ m ∈ ws', sc_Ok prog m) ∧
    ∀ m ∈ ws', m ∉ ws → sc_Done prog la ea el Jb ws' m (prog.len m.b)

/-- The walk `rec` with fuel `f`, from a state it can enter, with a set `ws` of distinct states it
can enter, and fuel for more states than are left, returns false only when it is done with its
start, and it leaves `sc_Post`. -/
def sc_Spec (prog : Prog) (la ea : Var) (el : Pos) (Jb : Pos → Pos → Bool)
    (rec : WState → Nat → List WState → List Key → Bool × List WState × List Key) (f : Nat) : Prop :=
  ∀ s end_ ws ks, sc_Ok prog s → ws.Nodup → (∀ m ∈ ws, sc_Ok prog m) → sc_N prog < f + ws.length →
    (rec s end_ ws ks).1 = false →
    sc_Post prog la ea el Jb ws (rec s end_ ws ks).2.1 ∧
      sc_Done prog la ea el Jb (rec s end_ ws ks).2.1 s end_

/-- The loop over the predecessors, with a walk that meets `sc_Spec`, returns false only when it
leaves `sc_Post` and the state of each predecessor in the set. -/
theorem sc_preds (prog : Prog) (la ea : Var) (el : Pos) (Jb : Pos → Pos → Bool)
    (rec : WState → Nat → List WState → List Key → Bool × List WState × List Key) (f : Nat)
    (hrec : sc_Spec prog la ea el Jb rec f) (t : WState) (ht : sc_Held prog t) :
    ∀ (ps : List Nat), (∀ p ∈ ps, p < prog.n) → ∀ (ws : List WState) (ks : List Key),
      ws.Nodup → (∀ m ∈ ws, sc_Ok prog m) → sc_N prog < f + 1 + ws.length →
      (predsLoop rec t prog.len ps ws ks).1 = false →
      sc_Post prog la ea el Jb ws (predsLoop rec t prog.len ps ws ks).2.1 ∧
        ∀ p ∈ ps, { t with b := p } ∈ (predsLoop rec t prog.len ps ws ks).2.1
  | [], _, ws, ks, hnd, hok, _, _ => by
    refine ⟨⟨⟨[], rfl⟩, hnd, hok, fun m hm hn => absurd hm hn⟩, fun _ hp => by cases hp⟩
  | p :: ps, hps, ws, ks, hnd, hok, hf, h => by
    have hp : p < prog.n := hps p (List.mem_cons_self ..)
    have hps' : ∀ q ∈ ps, q < prog.n := fun q hq => hps q (List.mem_cons_of_mem _ hq)
    by_cases hn : ({ t with b := p } : WState) ∈ ws
    · have heq : predsLoop rec t prog.len (p :: ps) ws ks = predsLoop rec t prog.len ps ws ks := by
        simp only [predsLoop, hn, ite_true]
      rw [heq] at h ⊢
      obtain ⟨hpost, hmem⟩ := sc_preds prog la ea el Jb rec f hrec t ht ps hps' ws ks hnd hok hf h
      refine ⟨hpost, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · obtain ⟨⟨l, hl⟩, _⟩ := hpost
        rw [hl]
        exact List.mem_append_right _ hn
      · exact hmem q hq
    · generalize hr : rec { t with b := p } (prog.len p) ({ t with b := p } :: ws) ks = r
      have heq : predsLoop rec t prog.len (p :: ps) ws ks =
          if r.1 then r else predsLoop rec t prog.len ps r.2.1 r.2.2 := by
        simp only [predsLoop, hn, ite_false, hr]
      rw [heq] at h ⊢
      cases hr1 : r.1 with
      | true => simp [hr1] at h
      | false =>
        rw [hr1] at h
        simp only [Bool.false_eq_true, ite_false] at h ⊢
        have hok1 : sc_Ok prog { t with b := p } := ⟨hp, ht⟩
        have hnd1 : ({ t with b := p } :: ws).Nodup := List.nodup_cons.mpr ⟨hn, hnd⟩
        have hokc : ∀ m ∈ ({ t with b := p } :: ws), sc_Ok prog m := by
          intro m hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact hok1
          · exact hok m hm
        have hfc : sc_N prog < f + ({ t with b := p } :: ws).length := by
          simp only [List.length_cons]
          omega
        have hrec' := hrec { t with b := p } (prog.len p) ({ t with b := p } :: ws) ks hok1 hnd1 hokc hfc
        rw [hr] at hrec'
        obtain ⟨⟨⟨l1, hl1⟩, hnd2, hok2, hdone2⟩, hdn⟩ := hrec' hr1
        have hf2 : sc_N prog < f + 1 + r.2.1.length := by
          rw [hl1]
          simp only [List.length_append, List.length_cons]
          omega
        obtain ⟨⟨⟨l2, hl2⟩, hnd3, hok3, hdone3⟩, hmem3⟩ :=
          sc_preds prog la ea el Jb rec f hrec t ht ps hps' r.2.1 r.2.2 hnd2 hok2 hf2 h
        have hsub : ∀ m ∈ r.2.1, m ∈ (predsLoop rec t prog.len ps r.2.1 r.2.2).2.1 := by
          intro m hm
          rw [hl2]
          exact List.mem_append_right _ hm
        have hnin : ({ t with b := p } : WState) ∈ r.2.1 := by
          rw [hl1]
          exact List.mem_append_right _ (List.mem_cons_self ..)
        refine ⟨⟨⟨l2 ++ l1 ++ [{ t with b := p }], ?_⟩, hnd3, hok3, ?_⟩, ?_⟩
        · rw [hl2, hl1]
          simp
        · intro m hm hmws
          by_cases hm2 : m ∈ r.2.1
          · by_cases hmn : m = { t with b := p }
            · subst hmn
              exact sc_done_mono hsub hdn
            · have : m ∉ ({ t with b := p } :: ws) := by
                simp only [List.mem_cons, not_or]
                exact ⟨hmn, hmws⟩
              exact sc_done_mono hsub (hdone2 m hm2 this)
          · exact hdone3 m hm hm2
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hsub _ hnin
          · exact hmem3 q hq

/-- **The walk with any fuel meets `sc_Spec`**: a walk with fuel for more states than are left
returns false only when it is done with every state it entered. -/
theorem sc_walk (prog : Prog) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) (la ea : Var) (el : Pos)
    (judge : List Key → Bool → Pos → Pos → Bool × List Key) (Jb : Pos → Pos → Bool)
    (hJ : ∀ ks o pd gd, judge ks o pd gd = (Jb pd gd, ks)) :
    ∀ f, sc_Spec prog la ea el Jb (prog.walkFrom la ea el judge f) f
  | 0 => by
    intro s end_ ws ks _ hnd hok hf _
    have := sc_bound prog hnd hok
    omega
  | f + 1 => by
    intro s end_ ws ks hs hnd hok hf h
    have hb := prog.scanState_b la ea el s.b end_ s
    have hheld := sc_scan_held prog la ea el s.b end_ s hs.2
    unfold sc_Done
    simp only [Prog.walkFrom] at h ⊢
    generalize prog.scanState la ea el s.b s end_ = t at h hb hheld ⊢
    obtain ⟨b', ld?, ed?, ps'⟩ := t
    simp only at hb
    subst hb
    have hstep : (predsLoop (prog.walkFrom la ea el judge f) ⟨s.b, ld?, ed?, ps'⟩ prog.len
          (prog.preds s.b) ws ks).1 = false →
        sc_Post prog la ea el Jb ws (predsLoop (prog.walkFrom la ea el judge f) ⟨s.b, ld?, ed?, ps'⟩
          prog.len (prog.preds s.b) ws ks).2.1 ∧
        ∀ p ∈ prog.preds s.b, ({ b := p, ld := ld?, ed := ed?, passed := ps' } : WState) ∈
          (predsLoop (prog.walkFrom la ea el judge f) ⟨s.b, ld?, ed?, ps'⟩ prog.len
            (prog.preds s.b) ws ks).2.1 :=
      sc_preds prog la ea el Jb _ f (sc_walk prog hpred la ea el judge Jb hJ f) _ hheld
        (prog.preds s.b) (hpred s.b) ws ks hnd hok (by omega)
    cases ld? with
    | none =>
      obtain ⟨hpost, hmem⟩ := hstep h
      exact ⟨hpost, fun _ _ h1 => (by cases h1), fun _ p hp => hmem p hp⟩
    | some ld =>
      cases ed? with
      | none =>
        obtain ⟨hpost, hmem⟩ := hstep h
        exact ⟨hpost, fun _ _ _ h1 => (by cases h1), fun _ p hp => hmem p hp⟩
      | some ed =>
        simp only [hJ] at h ⊢
        refine ⟨⟨⟨[], rfl⟩, hnd, hok, fun m hm hn => absurd hm hn⟩, ?_, ?_⟩
        · intro x y hx hy
          cases hx
          cases hy
          exact h
        · intro hn
          rcases hn with hn | hn <;> cases hn

/-- **One walk of `pairStores` returns true when a path reaches a pair the judge says true of.** -/
theorem sc_storesFrom (prog : Prog) (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n) (la ea : Var)
    (ll el : Pos) (judge : List Key → Bool → Pos → Pos → Bool × List Key) (Jb : Pos → Pos → Bool)
    (hJ : ∀ ks o pd gd, judge ks o pd gd = (Jb pd gd, ks)) (hll : ll.blk < prog.n) {ld ed : Pos}
    (hfd : prog.Found la ea el ld ed ⟨ll.blk, none, none, false⟩ ll.idx) (hj : Jb ld ed = true)
    (ks : List Key) : (prog.storesFrom la ea ll el judge ks).1 = true := by
  unfold Prog.storesFrom
  cases hr : (prog.walkFrom la ea el judge prog.walkFuel ⟨ll.blk, none, none, false⟩ ll.idx [] ks).1 with
  | true => rfl
  | false =>
    exfalso
    have hok : sc_Ok prog ⟨ll.blk, none, none, false⟩ :=
      ⟨hll, fun _ h => (by cases h), fun _ h => (by cases h)⟩
    have hfuel : sc_N prog < prog.walkFuel + ([] : List WState).length := by
      simp [Prog.walkFuel, sc_N]
    obtain ⟨⟨_, _, _, hdone⟩, hd⟩ := sc_walk prog hpred la ea el judge Jb hJ prog.walkFuel _ ll.idx [] ks
      hok List.nodup_nil (fun _ h => by cases h) hfuel hr
    exact sc_not_found prog la ea el Jb (fun m hm => hdone m hm (fun h => by cases h)) hfd hj hd

/-- **`pairStores` returns true when its walk reaches a pair of stores that the judge says true of.** -/
theorem Prog.pairStores_complete (prog : Prog)
    (hpred : ∀ b, ∀ p ∈ prog.preds b, p < prog.n)
    (J : List Key → Bool → Pos → Pos → Bool × List Key) (Jb : Pos → Pos → Bool)
    (hJ : ∀ ks o pd gd, J ks o pd gd = (Jb pd gd, ks))
    {pl gl pd gd : Pos} (hpl : pl.blk < prog.n) (hgl : gl.blk < prog.n)
    (hps : prog.PS pl gl pd gd) (hj : Jb pd gd = true) (ks : List Key) :
    (prog.pairStores J pl gl ks).1 = true := by
  unfold Prog.pairStores
  rcases hps with ⟨hb, hfd⟩ | ⟨hb, hfd⟩
  · have h1 := sc_storesFrom prog hpred .u .s pl gl J Jb hJ hpl hfd hj ks
    simp only [hb, Bool.not_false, ite_true, h1]
  · generalize (if !prog.loadBefore pl gl then prog.storesFrom .u .s pl gl J ks else (false, ks)) = r1
    cases h1 : r1.1 with
    | true => simp only [h1, ite_true]
    | false =>
      simp only [h1, Bool.false_eq_true, ite_false, hb, Bool.not_false, ite_true]
      exact sc_storesFrom prog hpred .s .u gl pl (fun ks o gd pd => J ks o pd gd) (fun gd pd => Jb pd gd)
        (fun ks o a b => hJ ks o b a) hgl hfd hj r1.2

end Molint.Memory
