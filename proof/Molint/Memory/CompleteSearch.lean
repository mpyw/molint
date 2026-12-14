import Molint.Memory.CompleteScan

/-!
# The search of the memory rule prunes no chain and runs out of no fuel

`pairGo` (Rule.lean) is a depth-first search with a set of the keys it has entered
(`(p.ref, g, p.flag)` of a pair that takes the edges of a block) and a fuel of `Prog.fuel`.
`Reaches` (CompleteDefs.lean) is its steps with neither. The proof shows what a search that
returns `false` leaves behind: every key it entered is closed (each pair a step from it reads is
stopped, is judged false, or was entered too), so no chain leaves what it entered, and the fuel is
never used up, since each deeper call adds a key that is new, and there are fewer keys than fuel.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-! ## The keys a search can enter -/

/-- The events of the program, as pairs of a block and an index. -/
def sr_evs (prog : Prog) : List (Nat × Nat) :=
  (List.range prog.n).flatMap fun b => (List.range (prog.len b)).map fun i => (b, i)

/-- The pointer values a pair in the universe can hold. -/
def sr_prefs (prog : Prog) : List PRef :=
  [.nilC, .lit, .out] ++ (List.range prog.n).map PRef.phi ++
    (sr_evs prog).map fun e => PRef.load e.1 e.2

/-- The values of the second result a pair in the universe can hold. -/
def sr_srefs (prog : Prog) : List SRef :=
  [.bad, .good, .out] ++ (List.range prog.n).map SRef.phi ++
    (sr_evs prog).map fun e => SRef.load e.1 e.2

/-- The keys of the pairs in the universe. -/
def sr_keys (prog : Prog) : List Key :=
  (sr_prefs prog).flatMap fun r => (sr_srefs prog).flatMap fun g => [(r, g, false), (r, g, true)]

theorem sr_length_flatMap_const {α β : Type} (f : α → List β) (c : Nat) :
    ∀ l : List α, (∀ x ∈ l, (f x).length = c) → (l.flatMap f).length = l.length * c
  | [], _ => by simp
  | x :: l, h => by
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), sr_length_flatMap_const f c l (fun y hy => h y (by simp [hy]))]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sr_sum_blocks (G : Option Block → Nat) : ∀ l : List Block,
    ((List.range l.length).map fun b => G l[b]?).sum = (l.map fun blk => G (some blk)).sum
  | [] => by simp
  | x :: l => by
    rw [List.length_cons, List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.sum_cons, Function.comp_def,
      List.getElem?_cons_zero, Nat.succ_eq_add_one, List.getElem?_cons_succ]
    rw [sr_sum_blocks G l]

/-- There are as many events as `Prog.size` counts. -/
theorem sr_evs_length (prog : Prog) : (sr_evs prog).length = prog.size := by
  unfold sr_evs Prog.size
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  have := sr_sum_blocks (fun o => match o with | some blk => blk.events.length | none => 0)
    prog.blocks
  simp only at this
  rw [← this]
  congr 1
  apply List.map_congr_left
  intro b _
  unfold Prog.len Prog.events
  cases prog.blocks[b]? <;> rfl

theorem sr_keys_length (prog : Prog) :
    (sr_keys prog).length = 2 * ((prog.n + 3 + prog.size) * (prog.n + 3 + prog.size)) := by
  have hp : (sr_prefs prog).length = prog.n + 3 + prog.size := by
    simp only [sr_prefs, List.length_append, List.length_map, List.length_range, sr_evs_length]
    simp only [List.length_cons, List.length_nil]
    omega
  have hs : (sr_srefs prog).length = prog.n + 3 + prog.size := by
    simp only [sr_srefs, List.length_append, List.length_map, List.length_range, sr_evs_length]
    simp only [List.length_cons, List.length_nil]
    omega
  have hin : ∀ r : PRef,
      ((sr_srefs prog).flatMap fun g => [(r, g, false), (r, g, true)]).length =
        (prog.n + 3 + prog.size) * 2 := by
    intro r
    rw [sr_length_flatMap_const _ 2 _ (fun g _ => by simp), hs]
  unfold sr_keys
  rw [sr_length_flatMap_const _ ((prog.n + 3 + prog.size) * 2) _ (fun r _ => hin r), hp]
  rw [← Nat.mul_assoc, Nat.mul_comm _ 2]

theorem sr_mem_evs {prog : Prog} {b i : Nat} {e : Event} (h : prog.eventAt ⟨b, i⟩ = some e) :
    (b, i) ∈ sr_evs prog := by
  have hb := prog.events_lt (b := b) (i := i) h
  have hi : i < prog.len b := (List.getElem?_eq_some_iff.mp h).1
  unfold sr_evs
  simp only [List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  exact ⟨b, hb, i, hi, rfl, rfl⟩

theorem sr_mem_prefs {prog : Prog} {r : PRef} (h : r.InUniv prog) : r ∈ sr_prefs prog := by
  unfold sr_prefs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range]
  cases r with
  | nilC => simp
  | lit => simp
  | out => simp
  | phi z => exact .inl (.inr ⟨z, Prog.hasU_lt h, rfl⟩)
  | load b i => exact .inr ⟨(b, i), sr_mem_evs h, rfl⟩

theorem sr_mem_srefs {prog : Prog} {g : SRef} (h : g.InUniv prog) : g ∈ sr_srefs prog := by
  unfold sr_srefs
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
    List.mem_range]
  cases g with
  | bad => simp
  | good => simp
  | out => simp
  | phi z => exact .inl (.inr ⟨z, Prog.hasS_lt h, rfl⟩)
  | load b i => exact .inr ⟨(b, i), sr_mem_evs h, rfl⟩

/-- The key of a pair in the universe is one of `sr_keys`. -/
theorem sr_mem_keys {prog : Prog} {p : Alt} {g : SRef} (hp : p.ref.InUniv prog)
    (hg : g.InUniv prog) : ((p.ref, g, p.flag) : Key) ∈ sr_keys prog := by
  unfold sr_keys
  simp only [List.mem_flatMap]
  refine ⟨p.ref, sr_mem_prefs hp, g, sr_mem_srefs hg, ?_⟩
  cases p.flag <;> simp

/-! ## The keys not yet entered -/

/-- The keys of the universe that are not in `S`. -/
def sr_rem (prog : Prog) (S : List Key) : Nat :=
  ((sr_keys prog).filter fun κ => decide (κ ∉ S)).length

theorem sr_filter_via {α : Type} {p q : α → Bool} (l : List α) (h : ∀ a, q a = true → p a = true) :
    l.filter q = (l.filter p).filter q := by
  rw [List.filter_filter]
  congr 1
  funext a
  cases hq : q a
  · simp
  · simp [h a hq]

theorem sr_rem_mono {prog : Prog} {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') :
    sr_rem prog S' ≤ sr_rem prog S := by
  unfold sr_rem
  rw [sr_filter_via (sr_keys prog) (p := fun κ => decide (κ ∉ S)) (q := fun κ => decide (κ ∉ S'))]
  · exact List.length_filter_le _ _
  · intro κ hκ
    simp only [decide_eq_true_eq] at hκ ⊢
    exact fun hS => hκ (h κ hS)

theorem sr_rem_lt {prog : Prog} {S : List Key} {κ : Key} (hk : κ ∈ sr_keys prog)
    (hn : κ ∉ S) : sr_rem prog (κ :: S) < sr_rem prog S := by
  unfold sr_rem
  rw [sr_filter_via (sr_keys prog) (p := fun κ => decide (κ ∉ S))
    (q := fun x => decide (x ∉ κ :: S))]
  · rw [List.length_filter_lt_length_iff_exists]
    exact ⟨κ, by simp [hk, hn], by simp⟩
  · intro x hx
    simp only [decide_eq_true_eq, List.mem_cons, not_or] at hx ⊢
    exact hx.2

theorem sr_rem_nil (prog : Prog) : sr_rem prog [] = (sr_keys prog).length := by
  simp [sr_rem]

/-! ## The steps stay in the universe -/

theorem sr_placedP {prog : Prog} {c : Nat} {r : PRef} (h : r.Placed prog c) : r.InUniv prog := by
  cases r <;> simp_all [PRef.Placed, PRef.InUniv]

theorem sr_placedS {prog : Prog} {c : Nat} {r : SRef} (h : r.Placed prog c) : r.InUniv prog := by
  cases r <;> simp_all [SRef.Placed, SRef.InUniv]

theorem sr_settle {prog : Prog} {p0 p : Alt} (hs : p0.settle = (p, false))
    (h : p0.ref.InUniv prog) : p.ref.InUniv prog := by
  rcases settle_ref hs with hr | ⟨hr, -⟩
  · rw [hr]; exact h
  · rw [hr]; trivial

/-- An alternative of the pointer along an edge is in the universe. -/
theorem sr_stepP {prog : Prog} (hf : prog.WfFacts) {blk k : Nat} {p pa : Alt}
    (hp : p.ref.InUniv prog) (hpa : pa ∈ prog.stepP blk k p) : pa.ref.InUniv prog := by
  unfold Prog.stepP at hpa
  cases hr : p.ref with
  | phi z =>
    rw [hr] at hpa hp
    by_cases hz : z = blk
    · subst hz
      cases hek : (prog.edges z)[k]? with
      | none =>
        simp only [hek, ite_true, List.mem_singleton] at hpa
        rw [hpa, hr]; exact hp
      | some e =>
        simp only [hek, ite_true, List.mem_singleton] at hpa
        rw [hpa]
        exact sr_placedP (hf.edgeU z hp e (List.mem_of_getElem? hek)).1
    · simp only [hz, ite_false, List.mem_singleton] at hpa
      rw [hpa, hr]; exact hp
  | load b i =>
    rw [hr] at hpa hp
    by_cases hc : (prog.fu && prog.dominates blk b) = true
    · simp only [hc, ite_true, List.mem_filterMap] at hpa
      obtain ⟨d, -, hd⟩ := hpa
      cases hsd : prog.storedU d with
      | none => simp [hsd] at hd
      | some oc =>
        obtain ⟨op, chk⟩ := oc
        simp only [hsd, Option.map_some, Option.some.injEq] at hd
        rw [← hd]
        have := (prog.storedU_const hf hsd).1
        cases op <;> simp_all [PRef.isConst, PRef.InUniv]
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_singleton] at hpa
      rw [hpa, hr]; exact hp
  | nilC | lit | out =>
    rw [hr] at hpa
    simp only [List.mem_singleton] at hpa
    rw [hpa, hr]; trivial

/-- An alternative of the second result along an edge is in the universe. -/
theorem sr_stepS {prog : Prog} (hf : prog.WfFacts) {blk k : Nat} {g ga : SRef}
    (hg : g.InUniv prog) (hga : ga ∈ prog.stepS blk k g) : ga.InUniv prog := by
  unfold Prog.stepS at hga
  cases g with
  | phi z =>
    by_cases hz : z = blk
    · subst hz
      cases hek : (prog.edges z)[k]? with
      | none =>
        simp only [hek, ite_true, List.mem_singleton] at hga
        rw [hga]; exact hg
      | some e =>
        simp only [hek, ite_true, List.mem_singleton] at hga
        rw [hga]
        exact sr_placedS (hf.edgeS z hg e (List.mem_of_getElem? hek)).1
    · simp only [hz, ite_false, List.mem_singleton] at hga
      rw [hga]; exact hg
  | load b i =>
    by_cases hc : (prog.fs && prog.dominates blk b) = true
    · simp only [hc, ite_true, List.mem_filterMap] at hga
      obtain ⟨d, -, hd⟩ := hga
      have := prog.storedS_const hf hd
      cases ga <;> simp_all [SRef.isConst, SRef.InUniv]
    · simp only [hc, Bool.false_eq_true, ite_false, List.mem_singleton] at hga
      rw [hga]; exact hg
  | bad | good | out =>
    simp only [List.mem_singleton] at hga
    rw [hga]; trivial

/-! ## The leaf: a pair of loads walked back to its stores -/

theorem sr_predsLoop_ks {rec : WState → Nat → List WState → List Key → Bool × List WState × List Key}
    (hrec : ∀ n l ws ks, (rec n l ws ks).2.2 = ks) (s : WState) (len : Nat → Nat) :
    ∀ ps ws ks, (predsLoop rec s len ps ws ks).2.2 = ks
  | [], _, _ => rfl
  | p :: ps, ws, ks => by
    simp only [predsLoop]
    split
    · exact sr_predsLoop_ks hrec s len ps ws ks
    · split
      · exact hrec _ _ _ _
      · rw [sr_predsLoop_ks hrec s len ps, hrec]

theorem sr_walkFrom_ks {prog : Prog} {la ea : Var} {el : Pos}
    {J : List Key → Bool → Pos → Pos → Bool × List Key} (hJ : ∀ ks o pd gd, (J ks o pd gd).2 = ks) :
    ∀ f s0 e ws ks, (prog.walkFrom la ea el J f s0 e ws ks).2.2 = ks
  | 0, _, _, _, _ => rfl
  | f + 1, s0, e, ws, ks => by
    simp only [Prog.walkFrom]
    split
    · exact hJ _ _ _ _
    · exact sr_predsLoop_ks (fun n l ws ks => sr_walkFrom_ks hJ f n l ws ks) _ _ _ _ _

/-- With a judge that leaves the set of pairs as it is, so does `pairStores`. -/
theorem sr_pairStores_ks {prog : Prog} {J : List Key → Bool → Pos → Pos → Bool × List Key}
    (hJ : ∀ ks o pd gd, (J ks o pd gd).2 = ks) (pl gl : Pos) (ks : List Key) :
    (prog.pairStores J pl gl ks).2 = ks := by
  have h1 : ∀ ks, (prog.storesFrom .u .s pl gl J ks).2 = ks := fun ks =>
    sr_walkFrom_ks hJ _ _ _ _ _
  have h2 : ∀ ks, (prog.storesFrom .s .u gl pl (fun ks o gd pd => J ks o pd gd) ks).2 = ks :=
    fun ks => sr_walkFrom_ks (fun ks o gd pd => hJ ks o pd gd) _ _ _ _ _
  simp only [Prog.pairStores]
  cases hb1 : prog.loadBefore pl gl <;> cases hb2 : prog.loadBefore gl pl <;>
    simp only [Bool.not_false, Bool.not_true, ite_true, ite_false, Bool.false_eq_true] <;>
    (try split) <;> simp [h1, h2]

/-- `pairGo` on a pair of constants judges them whole, with `later` or without, and leaves the
set as it is. -/
theorem sr_pairGo_const {prog : Prog} {later : Bool} {f : Nat} (hf1 : 1 ≤ f) (seen : List Key)
    {op : PRef} {chk : Check} {flag : Bool} {sop : SRef} (hop : op.isConst = true)
    (hsop : sop.isConst = true) :
    pairGo prog later f seen { ref := op, check := chk, flag := flag } sop =
      ((pairGo prog true 1 [] { ref := op, check := chk, flag := flag } sop).1, seen) := by
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  cases op <;> simp [PRef.isConst] at hop <;> cases sop <;> simp [SRef.isConst] at hsop <;>
    cases chk <;> simp [pairGo, Alt.settle, Prog.pairBlock, blockOf, Prog.followedP,
      Prog.followedS]

/-- The judge of `pairStores` in `pairGo` is `jv`, once there is fuel, whether or not the two
stores are of one visit. -/
theorem sr_judge {prog : Prog} (hf : prog.WfFacts) {later : Bool} {f : Nat} (hf1 : 1 ≤ f)
    (flag : Bool) (ks : List Key) (one : Bool) (pd gd : Pos) :
    (match prog.storedU pd, prog.storedS gd with
      | some (op, chk), some sop =>
        if later && !one then
          ((pairGo prog false f [] { ref := op, check := chk, flag := flag } sop).1, ks)
        else pairGo prog later f ks { ref := op, check := chk, flag := flag } sop
      | _, _ => (false, ks)) = (prog.jv flag pd gd, ks) := by
  unfold Prog.jv
  cases hu : prog.storedU pd with
  | none => simp
  | some oc =>
    obtain ⟨op, chk⟩ := oc
    cases hs : prog.storedS gd with
    | none => simp
    | some sop =>
      simp only
      have hc := fun l seen => sr_pairGo_const (prog := prog) (later := l) hf1 seen
        (chk := chk) (flag := flag) (prog.storedU_const hf hu).1 (prog.storedS_const hf hs)
      split
      · rw [hc false []]
      · exact hc later ks

theorem sr_followedP {prog : Prog} {r : PRef} {pl : Pos} (h : prog.followedP r = some pl)
    (hu : r.InUniv prog) : pl.blk < prog.n := by
  cases r with
  | load b i =>
    simp only [Prog.followedP] at h
    split at h
    · cases h
      exact prog.events_lt (b := b) (i := i) hu
    · cases h
  | _ => simp [Prog.followedP] at h

theorem sr_followedS {prog : Prog} {r : SRef} {gl : Pos} (h : prog.followedS r = some gl)
    (hu : r.InUniv prog) : gl.blk < prog.n := by
  cases r with
  | load b i =>
    simp only [Prog.followedS] at h
    split at h
    · cases h
      exact prog.events_lt (b := b) (i := i) hu
    · cases h
  | _ => simp [Prog.followedS] at h

/-! ## What a search leaves behind -/

/-- The search is done with the pair as it is read: a check stops it, it is a pair with no
φ-node that is not judged true, or its key was entered. -/
def sr_Covered (prog : Prog) (S : List Key) (p0 : Alt) (g : SRef) : Prop :=
  ∀ p nn, p0.settle = (p, nn) →
    nn = true ∨ (prog.pairBlock true p g = none ∧ ¬ prog.Leaf p g) ∨ ((p.ref, g, p.flag) : Key) ∈ S

/-- The settled pair a key stands for. -/
def sr_alt (κ : Key) : Alt := ⟨κ.1, .absent, κ.2.2⟩

/-- Every step from the entered key `κ` reads a pair that is covered, and a key of a pair with
no φ-node (two loads) is not judged true. -/
def sr_Closed (prog : Prog) (S : List Key) (κ : Key) : Prop :=
  (∀ blk, prog.pairBlock true (sr_alt κ) κ.2.1 = some blk → ∀ k, k < (prog.edges blk).length →
    ∀ pa ∈ prog.stepP blk k (sr_alt κ), ∀ ga ∈ prog.stepS blk k κ.2.1, sr_Covered prog S pa ga) ∧
  (prog.pairBlock true (sr_alt κ) κ.2.1 = none → ¬ prog.Leaf (sr_alt κ) κ.2.1)

/-- The result `r` of a search from the set `S`: it adds keys `ex` to the set, and when it is
`false`, `P` holds of the set it returns and every key it added is closed. -/
def sr_Res (prog : Prog) (P : List Key → Prop) (S : List Key) (r : Bool × List Key) : Prop :=
  ∃ ex, r.2 = ex ++ S ∧ (r.1 = false → P r.2 ∧ ∀ κ ∈ ex, sr_Closed prog r.2 κ)

theorem sr_Covered.mono {prog : Prog} {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') {p0 : Alt}
    {g : SRef} (hc : sr_Covered prog S p0 g) : sr_Covered prog S' p0 g := by
  intro p nn hs
  rcases hc p nn hs with h1 | h1 | hm
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr (h _ hm))

theorem sr_Closed.mono {prog : Prog} {S S' : List Key} (h : ∀ κ ∈ S, κ ∈ S') {κ : Key}
    (hc : sr_Closed prog S κ) : sr_Closed prog S' κ :=
  ⟨fun blk hb k hk pa hpa ga hga => (hc.1 blk hb k hk pa hpa ga hga).mono h, hc.2⟩

theorem sr_Res.imp {prog : Prog} {P P' : List Key → Prop} (hP : ∀ T, P T → P' T)
    {S : List Key} {r : Bool × List Key} (h : sr_Res prog P S r) : sr_Res prog P' S r := by
  obtain ⟨ex, h2, h1⟩ := h
  exact ⟨ex, h2, fun hf => ⟨hP _ (h1 hf).1, (h1 hf).2⟩⟩

/-- A loop of `firstTrue` over `l` returns `false` only when each call did, and then what each
call leaves behind holds of the set the loop returns. -/
theorem sr_firstTrue {α : Type} {prog : Prog} {step : List Key → α → Bool × List Key}
    {P : α → List Key → Prop} (hmono : ∀ x T T', (∀ κ ∈ T, κ ∈ T') → P x T → P x T')
    {S0 : List Key} :
    ∀ (l : List α), (∀ x ∈ l, ∀ S, (∃ ex, S = ex ++ S0) → sr_Res prog (P x) S (step S x)) →
      ∀ S, (∃ ex, S = ex ++ S0) →
        sr_Res prog (fun T => ∀ x ∈ l, P x T) S (firstTrue step l S)
  | [], _, _, _ => ⟨[], by simp [firstTrue], fun _ => ⟨by simp, by simp⟩⟩
  | x :: l, hst, S, hS => by
    obtain ⟨ex1, h1, hres1⟩ := hst x (by simp) S hS
    simp only [firstTrue]
    by_cases hr : (step S x).1 = true
    · simp only [hr, ite_true]
      exact ⟨ex1, h1, fun h => by simp [hr] at h⟩
    · have hr' : (step S x).1 = false := by simpa using hr
      simp only [hr', Bool.false_eq_true, ite_false]
      obtain ⟨hP1, hcl1⟩ := hres1 hr'
      have hS' : ∃ ex, (step S x).2 = ex ++ S0 := by
        obtain ⟨e0, rfl⟩ := hS
        exact ⟨ex1 ++ e0, by rw [h1, List.append_assoc]⟩
      obtain ⟨ex2, h2, hres2⟩ :=
        sr_firstTrue hmono l (fun y hy => hst y (by simp [hy])) _ hS'
      refine ⟨ex2 ++ ex1, by rw [h2, h1, List.append_assoc], fun hf => ?_⟩
      obtain ⟨hP2, hcl2⟩ := hres2 hf
      have hsub : ∀ κ ∈ (step S x).2, κ ∈ (firstTrue step l (step S x).2).2 := by
        intro κ hκ
        rw [h2]
        exact List.mem_append_right _ hκ
      refine ⟨?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hmono _ _ _ hsub hP1
        · exact hP2 y hy
      · intro κ hκ
        rcases List.mem_append.mp hκ with h | h
        · exact hcl2 κ h
        · exact (hcl1 κ h).mono hsub

/-- The loop over the edges of `blk` returns `false` only when every pair a step reads is
covered by the set it returns. -/
theorem sr_edgeLoop {prog : Prog} {blk : Nat} {p : Alt} {g : SRef}
    {rec : List Key → Alt → SRef → Bool × List Key} {S0 : List Key}
    (hrec : ∀ k, k < (prog.edges blk).length → ∀ pa ∈ prog.stepP blk k p,
      ∀ ga ∈ prog.stepS blk k g, ∀ S, (∃ ex, S = ex ++ S0) →
        sr_Res prog (fun T => sr_Covered prog T pa ga) S (rec S pa ga)) :
    sr_Res prog (fun T => ∀ k, k < (prog.edges blk).length → ∀ pa ∈ prog.stepP blk k p,
        ∀ ga ∈ prog.stepS blk k g, sr_Covered prog T pa ga) S0
      (edgeLoop rec prog blk p g (List.range (prog.edges blk).length) S0) := by
  unfold edgeLoop
  refine sr_Res.imp (fun T h k hk => h k (List.mem_range.mpr hk))
    (sr_firstTrue (P := fun k T => ∀ pa ∈ prog.stepP blk k p, ∀ ga ∈ prog.stepS blk k g,
        sr_Covered prog T pa ga)
      (fun _ _ _ hs h pa hpa ga hga => (h pa hpa ga hga).mono hs) _ ?_ S0 ⟨[], rfl⟩)
  intro k hk S hS
  have hk' := List.mem_range.mp hk
  exact sr_firstTrue (P := fun pa T => ∀ ga ∈ prog.stepS blk k g, sr_Covered prog T pa ga)
    (fun _ _ _ hs h ga hga => (h ga hga).mono hs) _
    (fun pa hpa S' hS' => sr_firstTrue (P := fun ga T => sr_Covered prog T pa ga)
      (fun _ _ _ hs h => h.mono hs) _ (fun ga hga => hrec k hk' pa hpa ga hga) S' hS') S hS

/-- At a pair of loads of followed variables, `pairGo` enters the key of the pair and hands
`pairStores` a judge that says what `jv` says. It returns `false` only when the key was entered
before, or when no pair of stores the walk reaches is judged true, that is, when the pair is not a
`Prog.Leaf`. -/
theorem sr_leafRes {prog : Prog} (hf : prog.WfFacts) {p0 p : Alt} {g : SRef} {pl gl : Pos}
    (hs : p0.settle = (p, false)) (hb : prog.pairBlock true p g = none)
    (hP : prog.followedP p.ref = some pl) (hG : prog.followedS g = some gl)
    (hpl : pl.blk < prog.n) (hgl : gl.blk < prog.n)
    {J : List Key → Bool → Pos → Pos → Bool × List Key}
    (hJ : ∀ ks o pd gd, J ks o pd gd = (prog.jv p.flag pd gd, ks)) (S : List Key) :
    sr_Res prog (fun T => sr_Covered prog T p0 g) S
      (if ((p.ref, g, p.flag) : Key) ∈ S then (false, S)
        else prog.pairStores J pl gl (((p.ref, g, p.flag) : Key) :: S)) := by
  by_cases hk : ((p.ref, g, p.flag) : Key) ∈ S
  · simp only [hk, ite_true]
    refine ⟨[], by simp, fun _ => ⟨?_, by simp⟩⟩
    intro p' nn' hs'
    rw [hs] at hs'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
    exact .inr (.inr hk)
  · simp only [hk, ite_false]
    have h2 := sr_pairStores_ks (prog := prog) (J := J) (fun ks o pd gd => by rw [hJ]) pl gl
      (((p.ref, g, p.flag) : Key) :: S)
    have hnl : (prog.pairStores J pl gl (((p.ref, g, p.flag) : Key) :: S)).1 = false →
        ¬ prog.Leaf p g := by
      intro hfalse hl
      simp only [Prog.Leaf, hP, hG] at hl
      obtain ⟨pd, gd, hps, hj⟩ := hl
      have := Prog.pairStores_complete prog hf.predLt J (prog.jv p.flag) hJ hpl hgl hps hj
        (((p.ref, g, p.flag) : Key) :: S)
      rw [hfalse] at this
      cases this
    refine ⟨[((p.ref, g, p.flag) : Key)], by rw [h2]; rfl, fun hfalse => ⟨?_, ?_⟩⟩
    · intro p' nn' hs'
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
      exact .inr (.inr (by rw [h2]; simp))
    · intro κ hκ
      simp only [List.mem_singleton] at hκ
      subst hκ
      have hpe : sr_alt ((p.ref, g, p.flag) : Key) = p := by
        have := settle_absent hs
        obtain ⟨r, c', f'⟩ := p
        simp_all [sr_alt]
      refine ⟨fun blk hb' => ?_, fun _ => ?_⟩
      · rw [hpe, hb] at hb'
        cases hb'
      · rw [hpe]
        exact hnl hfalse

/-- **The search returns `false` only when no chain leaves what it entered.** A call enters keys
that are new, and each is closed when the call returns. There are fewer keys left than depth,
with one to spare for the judge of a pair of loads, so the depth is never used up. -/
theorem sr_search {prog : Prog} (hf : prog.WfFacts) :
    ∀ (f : Nat) (S : List Key) (p0 : Alt) (g : SRef),
      p0.ref.InUniv prog → g.InUniv prog → sr_rem prog S + 1 < f →
      sr_Res prog (fun T => sr_Covered prog T p0 g) S (pairGo prog true f S p0 g) := by
  intro f
  induction f with
  | zero => intro S p0 g _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f ih =>
    intro S p0 g hp0 hg hrem
    simp only [pairGo]
    rcases hs : p0.settle with ⟨p, nn⟩
    cases nn
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hp : p.ref.InUniv prog := sr_settle hs hp0
      cases hb : prog.pairBlock true p g with
      | none =>
        simp only
        have hf1 : 1 ≤ f := by omega
        cases hP : prog.followedP p.ref with
        | none =>
          simp only
          refine ⟨[], by simp, fun hfalse => ⟨?_, by simp⟩⟩
          intro p' nn' hs'
          rw [hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
          refine .inr (.inl ⟨hb, ?_⟩)
          simp only [Prog.Leaf, hP]
          simpa [Bool.and_eq_true] using hfalse
        | some pl =>
          cases hG : prog.followedS g with
          | none =>
            simp only
            refine ⟨[], by simp, fun hfalse => ⟨?_, by simp⟩⟩
            intro p' nn' hs'
            rw [hs] at hs'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
            refine .inr (.inl ⟨hb, ?_⟩)
            simp only [Prog.Leaf, hP, hG]
            simpa [Bool.and_eq_true] using hfalse
          | some gl =>
            simp only
            exact sr_leafRes hf hs hb hP hG (sr_followedP hP hp) (sr_followedS hG hg)
              (fun ks o pd gd => sr_judge hf hf1 p.flag ks o pd gd) S
      | some blk =>
        simp only
        by_cases hk : ((p.ref, g, p.flag) : Key) ∈ S
        · simp only [hk, ite_true]
          refine ⟨[], by simp, fun _ => ⟨?_, by simp⟩⟩
          intro p' nn' hs'
          rw [hs] at hs'
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
          exact .inr (.inr hk)
        · simp only [hk, ite_false]
          have hkey := sr_mem_keys (p := p) hp hg
          have hrem' : sr_rem prog (((p.ref, g, p.flag) : Key) :: S) + 1 < f := by
            have := sr_rem_lt hkey hk
            omega
          obtain ⟨ex, hex, hres⟩ := sr_edgeLoop (prog := prog) (blk := blk) (p := p) (g := g)
            (rec := pairGo prog true f) (S0 := ((p.ref, g, p.flag) : Key) :: S)
            (fun k _ pa hpa ga hga S' hS' => by
              obtain ⟨ex', hex'⟩ := hS'
              refine ih S' pa ga (sr_stepP hf hp hpa) (sr_stepS hf hg hga) ?_
              have := sr_rem_mono (prog := prog) (S := ((p.ref, g, p.flag) : Key) :: S)
                (S' := S') (by intro κ hκ; rw [hex']; exact List.mem_append_right _ hκ)
              omega)
          refine ⟨ex ++ [((p.ref, g, p.flag) : Key)], by rw [hex]; simp, fun hfalse => ?_⟩
          obtain ⟨hcov, hcl⟩ := hres hfalse
          have hmem : ((p.ref, g, p.flag) : Key) ∈
              (edgeLoop (pairGo prog true f) prog blk p g (List.range (prog.edges blk).length)
                (((p.ref, g, p.flag) : Key) :: S)).2 := by
            rw [hex]; simp
          refine ⟨?_, ?_⟩
          · intro p' nn' hs'
            rw [hs] at hs'
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
            exact .inr (.inr hmem)
          · intro κ hκ
            rcases List.mem_append.mp hκ with h | h
            · exact hcl κ h
            · simp only [List.mem_singleton] at h
              subst h
              have hpe : sr_alt ((p.ref, g, p.flag) : Key) = p := by
                have := settle_absent hs
                obtain ⟨r, c', f'⟩ := p
                simp_all [sr_alt]
              refine ⟨fun blk' hb' k hk' pa hpa ga hga => ?_, fun hn => ?_⟩
              · rw [hpe] at hb' hpa
                rw [hb] at hb'
                cases hb'
                exact hcov k hk' pa hpa ga hga
              · rw [hpe, hb] at hn
                cases hn
    · simp only [↓reduceIte]
      refine ⟨[], by simp, fun _ => ⟨?_, by simp⟩⟩
      intro p' nn' hs'
      rw [hs] at hs'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hs'
      exact .inl rfl

/-- **A chain of the rule's steps is found by the search.** -/
theorem pairGo_complete {prog : Prog} (hf : prog.WfFacts) {p0 : Alt} {g : SRef}
    (hp : p0.ref.InUniv prog) (hg : g.InUniv prog) (h : Reaches prog p0 g) :
    (pairGo prog true prog.fuel [] p0 g).1 = true := by
  cases hr : (pairGo prog true prog.fuel [] p0 g).1 with
  | true => rfl
  | false => ?_
  have hfuel : sr_rem prog [] + 1 < prog.fuel := by
    rw [sr_rem_nil, sr_keys_length]
    unfold Prog.fuel
    rw [Nat.mul_assoc 4]
    omega
  obtain ⟨ex, hex, hres⟩ := sr_search hf prog.fuel [] p0 g hp hg hfuel
  obtain ⟨hcov, hcl⟩ := hres hr
  have hclosed : ∀ q0 g', Reaches prog q0 g' →
      sr_Covered prog (pairGo prog true prog.fuel [] p0 g).2 q0 g' → False := by
    intro q0 g' hq
    induction hq with
    | @done p0' p' g' hs hb hl =>
      intro hc
      rcases hc _ _ hs with h | ⟨_, hn⟩ | hm
      · cases h
      · exact hn hl
      · have hmem : ((p'.ref, g', p'.flag) : Key) ∈ ex := by
          rw [hex] at hm
          simpa using hm
        have hpe : sr_alt ((p'.ref, g', p'.flag) : Key) = p' := by
          have := settle_absent hs
          obtain ⟨r, c', f'⟩ := p'
          simp_all [sr_alt]
        have := (hcl _ hmem).2 (by rw [hpe]; exact hb)
        rw [hpe] at this
        exact this hl
    | @step p0' p' pa g' ga blk k hs hb hk hpa hga _ ih =>
      intro hc
      rcases hc _ _ hs with h | ⟨hb', _⟩ | hm
      · cases h
      · rw [hb] at hb'; cases hb'
      · apply ih
        have hmem : ((p'.ref, g', p'.flag) : Key) ∈ ex := by
          rw [hex] at hm
          simpa using hm
        have hpe : sr_alt ((p'.ref, g', p'.flag) : Key) = p' := by
          have := settle_absent hs
          obtain ⟨r, c', f'⟩ := p'
          simp_all [sr_alt]
        have := (hcl _ hmem).1 blk (by rw [hpe]; exact hb) k hk
        rw [hpe] at this
        exact this pa hpa ga hga
  exact (hclosed p0 g h hcov).elim

end Molint.Memory
