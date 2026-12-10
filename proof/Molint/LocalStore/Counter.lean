import Molint.LocalStore.Silent

/-!
# Counterexamples: the rejected rules, the hypotheses, and what the rule keeps

A theorem about what the rule reports is worth only as much as its
hypotheses, and a hypothesis that nothing contradicts may be one too many.
Each rule that `design/rules.md` rejects has a program here that it reports
and that no run loads nil in, or that it misses. Each clause of `Prog.wf` that
costs something has a program that breaks it.

| Rejected rule, or hypothesis                          | Theorem                             |
| ----------------------------------------------------- | ----------------------------------- |
| follow a variable whose address escapes               | `escape_unsound`                    |
| (the completeness hypothesis `followed`)              | `escaped_nil_missed`                |
| read a load as the last store before it in the text   | `last_store_incomplete`, `last_keep_incomplete` |
| `u == nil` on `&T{}` counted (a dead check)           | `dead_check_unsound`                |
| a block that no edge reaches (the `shape` clause)     | `unreachable_unsound`               |
| a followed variable that a literal stores into (`holds`) | `holds_unsound`, `holds_incomplete` |

The rest are the programs the former FSL specs `local_store*` called
`reachable`, each now a theorem about what the rule reports and what a run
loads.

These theorems replace the former specs `local_store_escape` and
`local_store_last`, written in FSL and removed from the repository.
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-- Only the entry block, which nothing enters, can come first in a run: a run
that stands in the entry is the run of one block. -/
theorem Prog.valid_entry {prog : Prog} (h : prog.preds 0 = []) :
    ∀ {path : List Nat}, Valid prog path → path.head? = some 0 → path = [0]
  | _, .start, _ => rfl
  | _, .next (c := c) (b := b) (rest := rest) hv hp, hh => by
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    simp [h] at hp

/-- A program that is one block: every run is that block. -/
theorem Prog.returns_single {prog : Prog} (h : prog.preds 0 = []) (hret : prog.ret = 0)
    {path : List Nat} :
    prog.Returns path ↔ path = [0] ∧ ∃ v, prog.valueAt [0] prog.pos = some v ∧ v.reportable = true := by
  constructor
  · rintro ⟨hv, hh, hval⟩
    rw [hret] at hh
    have := Prog.valid_entry h hv hh
    subst this
    exact ⟨rfl, hval⟩
  · rintro ⟨rfl, hval⟩
    exact ⟨.start, by simp [hret], hval⟩

/-! ## Following an escaped variable -/

/-- `p = nil; defer func() { p = def }(); return`. The literal stores `def`
after the store of nil, and `return` loads what it left. The literal in the
rule's own example, `defer func() { if p == nil { p = def } }()`, has this
effect on the nil that reaches it, which is why `setsLit` stands for it. -/
def escProg (esc : Escape) : Prog where
  blocks := [⟨[], [.alloc, .store .nilC .absent, .hold .setsLit]⟩]
  ret := 0
  pos := 3
  escape := esc

/-- The rejected rule: every variable is followed, whatever holds its
address. -/
def Prog.followAllReports (prog : Prog) : Bool := prog.loadIsNil

/-- **The rule that follows a variable whose address escapes is unsound.** It
reports `p = nil; defer func() { p = def }(); return`, where the literal stores
into `p`, and no run loads nil. The rule does not follow it, so it is silent. -/
theorem escape_unsound (esc : Escape) (h : esc.followed = false) :
    (escProg esc).followAllReports = true ∧ (escProg esc).reports = false ∧
      ∀ path, ¬ (escProg esc).Returns path := by
  refine ⟨by cases esc <;> simp_all [escProg, Prog.followAllReports, Prog.loadIsNil,
    Prog.storesReaching, Prog.storesWalk, Prog.lastStore, Prog.badAt, Prog.eventAt, Prog.events,
    Event.stores, Op.isBad, Escape.followed],
    Prog.silent_unfollowed (by cases esc <;> simp_all [Prog.followed, escProg, Escape.followed]), ?_⟩
  intro path hr
  rw [Prog.returns_single (by simp [escProg, Prog.preds]) rfl] at hr
  obtain ⟨-, v, hv, hrep⟩ := hr
  simp [Prog.valueAt, Prog.after, Prog.runTo, escProg, Prog.eventAt, Prog.events, Event.exec,
    Effect.apply, Op.val, Check.apply] at hv
  subst hv
  simp [PV.reportable] at hrep

/-- `p = &T{}; defer func() { p = nil }(); return`. The literal stores nil
after the program's last store. -/
def missedProg (esc : Escape) : Prog where
  blocks := [⟨[], [.alloc, .store .built .absent, .hold .setsNil]⟩]
  ret := 0
  pos := 3
  escape := esc

/-- **The hypothesis of completeness is needed**: a run loads the nil constant
and the rule is silent, because the code that holds the address stored it. This
is the accepted gap; nilaway is the tool for it. -/
theorem escaped_nil_missed (esc : Escape) (h : esc.followed = false) :
    (missedProg esc).wf = true ∧ (missedProg esc).reports = false ∧
      ∃ path, (missedProg esc).Returns path := by
  have hf : (missedProg esc).followed = false := by
    cases esc <;> simp_all [Prog.followed, missedProg, Escape.followed]
  refine ⟨?_, Prog.silent_unfollowed hf, [0], .start, rfl, .nilC, ?_, rfl⟩
  · cases esc with
    | noEscape => simp [Escape.followed] at h
    | loadsOnly => simp [Escape.followed] at h
    | storesInto => decide
    | addrPassed => decide
  · simp [Prog.valueAt, Prog.after, Prog.runTo, missedProg, Prog.eventAt, Prog.events, Event.exec,
      Effect.apply, Op.val, Check.apply]

/-! ## Reading a load as the last store before it -/

/-- Every store, in the order of the text: block by block, and event by event
in a block. -/
def Prog.textStores (prog : Prog) : List Pos :=
  (List.range prog.n).flatMap fun b =>
    ((List.range (prog.len b)).filter fun i =>
      match prog.eventAt b i with
      | some e => e.stores
      | none => false).map fun i => ⟨b, i⟩

/-- The stores that stand before the load in the text. -/
def Prog.textBefore (prog : Prog) : List Pos :=
  prog.textStores.filter fun d => decide (d.blk < prog.ret ∨ (d.blk = prog.ret ∧ d.idx < prog.pos))

/-- The rejected rule: the load is the last store before it in the text. -/
def Prog.lastReports (prog : Prog) : Bool :=
  prog.followed && (prog.textBefore.getLast?.map prog.badAt).getD false

/-- The stores of the rejected rule, as `Prog.reports` reads them: when the
last store in the text is the only one that reaches, they agree. -/
def lastProg : Prog where
  -- `if a { p = nil } else if b { p = &T{} } else { p = &T{} }; return`
  blocks := [⟨[], [.alloc]⟩, ⟨[0], [.store .nilC .absent]⟩, ⟨[0], [.store .built .absent]⟩,
    ⟨[1, 2], []⟩]
  ret := 3
  pos := 0
  escape := .loadsOnly

/-- **The rule that reads the last store in the text is incomplete.** The last
store is the `&T{}`, so it is silent, and the run that takes the first arm loads
nil. -/
theorem last_store_incomplete :
    lastProg.wf = true ∧ lastProg.lastReports = false ∧ lastProg.reports = true ∧
      ∃ path, lastProg.Returns path := by
  refine ⟨by decide, by decide, by decide, [3, 1, 0], ?_, rfl, .nilC, by decide, rfl⟩
  exact .next (.next .start (by decide)) (by decide)

/-- `var p *T; if a { p = &T{} } else if b { p = &T{} }; return`: the last
arm stores nothing, so the zero of the `Alloc` goes through it. -/
def keepProg : Prog where
  blocks := [⟨[], [.alloc]⟩, ⟨[0], [.store .built .absent]⟩, ⟨[0], []⟩, ⟨[1, 2], []⟩]
  ret := 3
  pos := 0
  escape := .loadsOnly

/-- **The same rule misses the nil of the `Alloc`**, when the last arm in the
text stores nothing. -/
theorem last_keep_incomplete :
    keepProg.wf = true ∧ keepProg.lastReports = false ∧ keepProg.reports = true ∧
      ∃ path, keepProg.Returns path := by
  refine ⟨by decide, by decide, by decide, [3, 2, 0], ?_, rfl, .nilC, by decide, rfl⟩
  exact .next (.next .start (by decide)) (by decide)

/-! ## The hypotheses of `Prog.wf` that cost something -/

/-- `if q == nil { p = q }` where `q` is `&T{}`: a check that no run passes. -/
def deadProg : Prog where
  blocks := [⟨[], [.alloc, .store .built .isNil]⟩]
  ret := 0
  pos := 2
  escape := .noEscape

/-- **A check that an `&T{}` is nil, which no run passes, is reported.** It is the
accepted gap of `design/rules.md`, as in `p := &T{}; if p == nil { return p }`.
`Prog.wf` has the clause `deadCheck` for it. -/
theorem dead_check_unsound :
    deadProg.wf = false ∧ deadProg.reports = true ∧ ∀ path, ¬ deadProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  intro path hr
  rw [Prog.returns_single (by decide) rfl] at hr
  obtain ⟨-, v, hv, -⟩ := hr
  simp [Prog.valueAt, Prog.after, Prog.runTo, deadProg, Prog.eventAt, Prog.events, Event.exec,
    Op.val, Check.apply] at hv

/-- A store in a block that no edge enters. go/ssa deletes such a block. -/
def unreachableProg : Prog where
  blocks := [⟨[], [.alloc, .store .built .absent]⟩, ⟨[], [.store .nilC .absent]⟩,
    ⟨[0, 1], []⟩]
  ret := 2
  pos := 0
  escape := .noEscape

/-- A block that nothing enters, other than the entry, is not on any run. -/
theorem Valid.head_entry {prog : Prog} {c : Nat} {rest : List Nat}
    (hv : Valid prog (c :: rest)) (h : prog.preds c = []) : c = 0 ∧ rest = [] := by
  cases hv with
  | start => exact ⟨rfl, rfl⟩
  | next _ hp => simp [h] at hp

/-- **A block that the entry does not reach is reported.** No run goes
through it. `Prog.wf` has the clause `shape` for it. -/
theorem unreachable_unsound :
    unreachableProg.wf = false ∧ unreachableProg.reports = true ∧
      ∀ path, ¬ unreachableProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  intro path hr
  obtain ⟨hv, hh, v, hv', hrep⟩ := hr
  cases hv with
  | start => simp [unreachableProg] at hh
  | @next c b rest hv1 hp =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    have hpr : unreachableProg.preds unreachableProg.ret = [0, 1] := rfl
    subst hh
    rw [hpr] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · obtain ⟨-, rfl⟩ := Valid.head_entry hv1 rfl
      simp [Prog.valueAt, Prog.after, Prog.runTo, unreachableProg, Prog.eventAt, Prog.events,
        Prog.len, Event.exec, Op.val, Check.apply] at hv'
      subst hv'
      simp [PV.reportable] at hrep
    · obtain ⟨h1, -⟩ := Valid.head_entry hv1 rfl
      cases h1

/-- `p = nil; defer func() { log(p) }(); return`, where the literal is said to
only read `p`, and does not: it stores `&T{}`. -/
def holdsProg : Prog where
  blocks := [⟨[], [.alloc, .store .nilC .absent, .hold .setsLit]⟩]
  ret := 0
  pos := 3
  escape := .loadsOnly

/-- **A followed variable that code stores into is reported although no run
loads nil.** `Prog.wf` has the clause `holds`: a variable is followed only when
the code that holds its address only reads it. -/
theorem holds_unsound :
    holdsProg.wf = false ∧ holdsProg.reports = true ∧ ∀ path, ¬ holdsProg.Returns path := by
  refine ⟨by decide, by decide, ?_⟩
  intro path hr
  rw [Prog.returns_single (by decide) rfl] at hr
  obtain ⟨-, v, hv, hrep⟩ := hr
  simp [Prog.valueAt, Prog.after, Prog.runTo, holdsProg, Prog.eventAt, Prog.events, Event.exec,
    Effect.apply, Op.val, Check.apply] at hv
  subst hv
  simp [PV.reportable] at hrep

/-- The same, the other way: the literal stores nil after an `&T{}`. -/
def holdsProg' : Prog where
  blocks := [⟨[], [.alloc, .store .built .absent, .hold .setsNil]⟩]
  ret := 0
  pos := 3
  escape := .loadsOnly

/-- **A followed variable that code stores nil into is missed.** -/
theorem holds_incomplete :
    holdsProg'.wf = false ∧ holdsProg'.reports = false ∧ ∃ path, holdsProg'.Returns path := by
  refine ⟨by decide, by decide, [0], .start, rfl, .nilC, ?_, rfl⟩
  simp [Prog.valueAt, Prog.after, Prog.runTo, holdsProg', Prog.eventAt, Prog.events, Event.exec,
    Effect.apply, Op.val, Check.apply]

end Molint.LocalStore
