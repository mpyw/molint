import Molint.NilValue.Sound

/-!
# Completeness of the nil value rule

Every run that reaches the use with a bad value that the rule reports is
reported. No hypothesis of `Prog.wf` is needed: a run that gives a value has
already met every φ-node, edge and check the rule reads.

The proof has three steps.

1. A run that gives a reported bad value gives a chain of φ edges
   (`ReachesN`): the value of a φ-node is its latest edge's operand, read in
   a shorter run, until it is the constant, or a check that `v == bad` held.
   A check that `v != bad` held gives a value that is not bad, so no run that
   gives a reported bad value passes through one.
2. A chain can be taken without going round a cycle (`BadVia`): the rule
   keeps the φ-nodes it is judging in `vis`, and takes a cycle back to one as
   not bad, so the chain it needs mentions each φ-node once. Cutting a cycle
   out of a chain leaves a chain.
3. The rule finds a chain of that kind within `Prog.fuel` (`BadVia` and
   `isBadGo_of_via`): each φ-node on the way is a new one, and there are
   `prog.phis.length` of them.
-/

namespace Molint.NilValue

/-- A chain of φ edges that brings a reported bad value, of height `n`: a φ-node
takes the chain through one of its operands. -/
inductive ReachesN (prog : Prog) : Nat → Val → Check → Prop where
  | isBad (n : Nat) (v : Val) : ReachesN prog n v .isBad
  | bad (n : Nat) : ReachesN prog n .bad .absent
  | phi {n id k : Nat} {ph : Phi} {op : Operand} :
      prog.phis[id]? = some ph → ph.ops[k]? = some op → ReachesN prog n op.val op.check →
      ReachesN prog (n + 1) (.phi id) .absent

theorem notBad_apply {x w : PV} (h : Check.notBad.apply x = some w) : w = .good := by
  cases x <;> simp_all [Check.apply]

/-- A run that gives a reported bad value gives a chain. -/
theorem reaches_of_run (prog : Prog) :
    ∀ (path : List Visit) (v : Val) (chk : Check) (w : PV),
      (evalV prog path v).bind chk.apply = some w → w.reportable = true →
      ∃ n, ReachesN prog n v chk := by
  intro path
  induction path with
  | nil =>
    intro v chk w h hr
    cases chk with
    | isBad => exact ⟨0, .isBad 0 v⟩
    | notBad =>
      cases hv : evalV prog [] v with
      | none => simp [hv] at h
      | some x => simp [hv] at h; simp [notBad_apply h, PV.reportable] at hr
    | absent =>
      cases v with
      | bad => exact ⟨0, .bad 0⟩
      | built => simp [evalV, Check.apply] at h hr; subst h; simp [PV.reportable] at hr
      | out => simp [evalV, Check.apply] at h hr; subst h; simp [PV.reportable] at hr
      | phi id => simp [evalV] at h
  | cons vis rest ih =>
    intro v chk w h hr
    cases chk with
    | isBad => exact ⟨0, .isBad 0 v⟩
    | notBad =>
      cases hv : evalV prog (vis :: rest) v with
      | none => simp [hv] at h
      | some x => simp [hv] at h; simp [notBad_apply h, PV.reportable] at hr
    | absent =>
      cases v with
      | bad => exact ⟨0, .bad 0⟩
      | built => simp [evalV, Check.apply] at h; subst h; simp [PV.reportable] at hr
      | out => simp [evalV, Check.apply] at h; subst h; simp [PV.reportable] at hr
      | phi id =>
        cases hph : prog.phis[id]? with
        | none => simp [evalV, hph] at h
        | some ph =>
          by_cases hb : vis.blk = ph.blk
          · cases hk : ph.ops[vis.k]? with
            | none => simp [evalV, hph, hb, hk] at h
            | some op =>
              simp only [evalV, hph, hb, hk, ite_true, bind_absent] at h
              obtain ⟨m, hm⟩ := ih op.val op.check w h hr
              exact ⟨m + 1, .phi hph hk hm⟩
          · simp only [evalV, hph, hb, ite_false, bind_absent] at h
            exact ih (.phi id) .absent w (by simpa [bind_absent] using h) hr

/-- The chain the rule takes: each φ-node is new on it. `vis` holds the
φ-nodes being judged. -/
inductive BadVia (prog : Prog) : List Nat → Val → Check → Prop where
  | isBad (vis : List Nat) (v : Val) : BadVia prog vis v .isBad
  | bad (vis : List Nat) : BadVia prog vis .bad .absent
  | phi {vis : List Nat} {id k : Nat} {ph : Phi} {op : Operand} :
      id ∉ vis → prog.phis[id]? = some ph → ph.ops[k]? = some op →
      BadVia prog (id :: vis) op.val op.check → BadVia prog vis (.phi id) .absent

/-- A chain, with a cycle in it or not, gives a chain with no cycle through
the φ-nodes in `vis`, or reaches one of them: and the chain from there is as
short. -/
theorem via_of_reaches (prog : Prog) :
    ∀ (n : Nat) (v : Val) (chk : Check), ReachesN prog n v chk → ∀ vis : List Nat,
      BadVia prog vis v chk ∨ ∃ id ∈ vis, ∃ m ≤ n, ReachesN prog m (.phi id) .absent := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro v chk h vis
    cases h with
    | isBad => exact .inl (.isBad vis v)
    | bad => exact .inl (.bad vis)
    | @phi n' id k ph op hph hk h' =>
      by_cases hid : id ∈ vis
      · exact .inr ⟨id, hid, n' + 1, Nat.le_refl _, .phi hph hk h'⟩
      · rcases ih n' (Nat.lt_succ_self n') _ _ h' (id :: vis) with hvia | ⟨id', hid', m, hm, hr⟩
        · exact .inl (.phi hid hph hk hvia)
        · rcases List.mem_cons.mp hid' with rfl | hid'
          · rcases ih m (by omega) _ _ hr vis with hvia | ⟨id'', hid'', m', hm', hr'⟩
            · exact .inl hvia
            · exact .inr ⟨id'', hid'', m', by omega, hr'⟩
          · exact .inr ⟨id', hid', m, by omega, hr⟩

/-- The rule finds a chain with no cycle, if it has the depth. -/
theorem isBadGo_of_via (prog : Prog) :
    ∀ (vis : List Nat) (v : Val) (chk : Check), BadVia prog vis v chk →
      ∀ (fuel : Nat), vis.Nodup → (∀ x ∈ vis, x < prog.phis.length) →
        prog.phis.length + 2 ≤ vis.length + fuel → prog.isBadGo fuel vis v chk = true := by
  intro vis v chk h
  induction h with
  | isBad vis v =>
    intro fuel hnd hlt hf
    have hle : vis.length ≤ prog.phis.length := by
      have := List.Nodup.length_le_of_subset hnd
        (l₂ := List.range prog.phis.length) (fun x hx => List.mem_range.mpr (hlt x hx))
      simpa using this
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    simp [Prog.isBadGo]
  | bad vis =>
    intro fuel hnd hlt hf
    have hle : vis.length ≤ prog.phis.length := by
      have := List.Nodup.length_le_of_subset hnd
        (l₂ := List.range prog.phis.length) (fun x hx => List.mem_range.mpr (hlt x hx))
      simpa using this
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    simp [Prog.isBadGo]
  | @phi vis id k ph op hid hph hk _ ih =>
    intro fuel hnd hlt hf
    have hle : vis.length ≤ prog.phis.length := by
      have := List.Nodup.length_le_of_subset hnd
        (l₂ := List.range prog.phis.length) (fun x hx => List.mem_range.mpr (hlt x hx))
      simpa using this
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    have hidlt : id < prog.phis.length := (List.getElem?_eq_some_iff.mp hph).1
    have := ih f' (List.nodup_cons.mpr ⟨hid, hnd⟩)
      (by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hidlt
        · exact hlt x hx)
      (by simp only [List.length_cons]; omega)
    simp only [Prog.isBadGo, hid, ite_false, hph, List.any_eq_true]
    exact ⟨op, List.mem_of_getElem? hk, this⟩

/-- **Completeness.** A run that reaches the use with a bad value that the
rule reports is reported. The graph is any graph, with loops of any depth: it
needs no hypothesis of `Prog.wf`. -/
theorem Prog.reports_complete {prog : Prog} {path : List Visit} (h : prog.Returns path) :
    prog.reports = true := by
  obtain ⟨-, -, w, hw, hrep⟩ := h
  obtain ⟨n, hn⟩ := reaches_of_run prog path prog.retV prog.retCheck w hw hrep
  rcases via_of_reaches prog n _ _ hn [] with hvia | ⟨id, hid, -⟩
  · exact isBadGo_of_via prog [] _ _ hvia prog.fuel List.nodup_nil (by simp)
      (by simp [Prog.fuel])
  · simp at hid

/-- **The rule reports exactly when some run reaches the use with a bad
value that it reports.** -/
theorem Prog.reports_iff {prog : Prog} (hwf : prog.wf = true) :
    prog.reports = true ↔ ∃ path, prog.Returns path :=
  ⟨prog.reports_sound hwf, fun ⟨_, h⟩ => prog.reports_complete h⟩

end Molint.NilValue
