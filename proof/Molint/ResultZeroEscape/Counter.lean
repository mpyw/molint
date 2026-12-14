import Molint.ResultZeroEscape.Theorems

/-!
# Examples, and the rules that were rejected

Each documented row of "After the address escapes" in design/rules.md is a
program here, and a theorem says what the rule reports on it. The three
rules that design/implementation.md rejects are rules of their own, and each
has a program that breaks a claim. They are the reason a claim is worded as
it is: a rule that reports more, or stops less, is wrong in a way a theorem
shows.

The programs are small. A block lists its instructions and its
predecessors. `[alloc, pass, store true, read, plain]` is
`var r; sink(&r); r = mo.Result[int]{}; return r`.
-/

namespace Molint.ResultZeroEscape

/-! ## The documented rows -/

/-- `var r mo.Result[int]; sink(&r); r = mo.Result[int]{}; return r` -/
def sinkThenZero : Prog := ⟨[⟨[.alloc, .pass, .store true, .read, .plain], []⟩]⟩

theorem sinkThenZero_reported : sinkThenZero.reported = [(0, 2)] := by decide

/-- `sink(&r); r = mo.Result[int]{}; x := 1; _ = x; return r` -/
def zeroThenArithmetic : Prog :=
  ⟨[⟨[.alloc, .pass, .store true, .plain, .plain, .read, .plain], []⟩]⟩

theorem zeroThenArithmetic_reported : zeroThenArithmetic.reported = [(0, 2)] := by decide

/-- `r := mo.Result[int]{}; json.Unmarshal(data, &r); return r`: the store
comes before the escape. -/
def initThenDecode : Prog := ⟨[⟨[.alloc, .store true, .pass, .read, .plain], []⟩]⟩

theorem initThenDecode_silent : initThenDecode.reported = [] := by decide

/-- `r = mo.Result[int]{}; holder.p = &r; return r`: nothing runs on the way
to the read, and the store still comes before the escape. -/
def zeroThenHold : Prog := ⟨[⟨[.alloc, .store true, .hold, .read, .plain], []⟩]⟩

theorem zeroThenHold_silent : zeroThenHold.reported = [] := by decide

/-- `holder.p = &r; r = mo.Result[int]{}; fill(); return r`: `fill` may write
`r` through `holder.p`. -/
def heldThenCall : Prog := ⟨[⟨[.alloc, .hold, .store true, .call, .read, .plain], []⟩]⟩

theorem heldThenCall_silent : heldThenCall.reported = [] := by decide

/-- `sink(&r); r = mo.Result[int]{}; r = mo.Ok(1); return r`: the second
store replaces the zero. -/
def zeroThenOverwrite : Prog :=
  ⟨[⟨[.alloc, .pass, .store true, .store false, .read, .plain], []⟩]⟩

theorem zeroThenOverwrite_silent : zeroThenOverwrite.reported = [] := by decide

/-- One path that reaches the read with no call is enough:
`sink(&r); r = zero; if c { fill() }; return r`. -/
def onePathIsEnough : Prog :=
  ⟨[⟨[.alloc, .pass, .store true, .plain], []⟩,
    ⟨[.call, .plain], [0]⟩,
    ⟨[.read, .plain], [0, 1]⟩]⟩

theorem onePathIsEnough_reported : onePathIsEnough.reported = [(0, 2)] := by decide

/-- The escape on one path before the store is enough:
`if c { sink(&r) }; r = zero; return r`. -/
def escapeOnOnePath : Prog :=
  ⟨[⟨[.alloc, .plain], []⟩,
    ⟨[.pass, .plain], [0]⟩,
    ⟨[.store true, .read, .plain], [0, 1]⟩]⟩

theorem escapeOnOnePath_reported : escapeOnOnePath.reported = [(2, 0)] := by decide

/-- `for _, d := range ds { r = zero; json.Unmarshal(d, &r); use(r) }`: the
call is on the way, in each round. -/
def resetInLoop : Prog :=
  ⟨[⟨[.alloc, .plain], []⟩,
    ⟨[.store true, .pass, .read, .plain], [0, 1]⟩]⟩

theorem resetInLoop_silent : resetInLoop.reported = [] := by decide

/-- The deferred literal case: `defer func() { r = mo.Ok(1) }(); r = zero;
return r`, with `r` a named result. The closure holds `&r`, the `defer`
runs code, and `return r` loads `r` (a load that only feeds the store back
is no read), stores it back, runs the deferred calls, and loads again. -/
def deferRewrites : Prog :=
  ⟨[⟨[.alloc, .hold, .call, .store true, .plain, .store false, .call, .read, .plain], []⟩]⟩

theorem deferRewrites_silent : deferRewrites.reported = [] := by decide

/-- Two stores: only the second one reaches the read, and it is the zero. -/
def twoZeroes : Prog :=
  ⟨[⟨[.alloc, .pass, .store true, .store true, .read, .plain], []⟩]⟩

theorem twoZeroes_reported : twoZeroes.reported = [(0, 3)] := by decide

/-! ## Rule 1: report every zero stored into a variable whose address escapes

`r := mo.Result[int]{}; json.Unmarshal(data, &r); return r` is reported, and
so is a loop that resets `r` before each decode. Both are ordinary code, and
the zero is not what the read sees: the decoder writes `r`. -/

def Prog.reportsEvery (prog : Prog) (b i : Nat) : Bool :=
  prog.opAt (b, i) == .store true && !(prog.slotsWhere Op.escapes).isEmpty

theorem initThenDecode_wf : initThenDecode.wf = true := by decide

theorem initThenDecode_reportsEvery : initThenDecode.reportsEvery 0 1 = true := by decide

/-- **Reporting every escaped store is unsound.** On `initThenDecode` no run
reads the store's zero after the address escaped with no code in between:
the call to the decoder is always there. The store is reported by this rule
and by no run. -/
theorem every_escaped_store_unsound :
    initThenDecode.wf = true ∧ initThenDecode.reportsEvery 0 1 = true ∧
    ∀ rd ps s, initThenDecode.opAt rd = .read → Along initThenDecode (0, 0) ps rd →
      Runs initThenDecode ps St.init s → ¬ s.reads (0, 1) :=
  ⟨initThenDecode_wf, initThenDecode_reportsEvery,
    initThenDecode.no_clean_read_of_silent initThenDecode_wf (by decide)⟩

/-! ## Rule 2: stop only at a call that takes `&r`

`holder.p = &r; r = mo.Result[int]{}; fill(); return r` is reported, though
`fill` may write `r` through `holder.p`. So is a function whose deferred
literal writes `r`, since the defer takes no `&r` at the return. The rule
takes `call` as no more than `plain`. -/

/-- The program with each `call` taken as `plain`. -/
def Prog.relax (prog : Prog) : Prog :=
  ⟨prog.blocks.map fun b => { b with ops := b.ops.map fun o => if o == .call then .plain else o }⟩

/-- The rule that only a call that takes `&r` stops. -/
def Prog.reportsOnlyAddr (prog : Prog) (b i : Nat) : Bool := prog.relax.reports b i

theorem heldThenCall_wf : heldThenCall.wf = true := by decide

theorem heldThenCall_reportsOnlyAddr : heldThenCall.reportsOnlyAddr 0 2 = true := by decide

/-- **Stopping only at a call that takes `&r` is unsound.** On `heldThenCall`
the rule reports the store and no run reads its zero with no code in between:
`fill()` is on the only path. -/
theorem only_addr_calls_stop_unsound :
    heldThenCall.wf = true ∧ heldThenCall.reportsOnlyAddr 0 2 = true ∧
    ∀ rd ps s, heldThenCall.opAt rd = .read → Along heldThenCall (0, 0) ps rd →
      Runs heldThenCall ps St.init s → ¬ s.reads (0, 2) :=
  ⟨heldThenCall_wf, heldThenCall_reportsOnlyAddr,
    heldThenCall.no_clean_read_of_silent heldThenCall_wf (by decide)⟩

/-- And the holder does erase the zero: some run reads a value that is not
the zero. -/
theorem heldThenCall_erased :
    ∃ ps s, Along heldThenCall (0, 0) ps (0, 4) ∧ Runs heldThenCall ps St.init s ∧
      s.zero = false := by
  refine ⟨[(0, 0), (0, 1), (0, 2), (0, 3)], ⟨true, false, none, true, false⟩, ?_, ?_, rfl⟩
  · exact .cons (.inBlock (by decide)) (.cons (.inBlock (by decide))
      (.cons (.inBlock (by decide)) (.cons (.inBlock (by decide)) .nil)))
  · exact .cons (by exact .alloc) (.cons (by exact .hold) (.cons (by exact .store true)
      (.cons (by exact .callWrite false rfl) .nil)))

/-! ## Rule 3: report only when every path is clean

A rule that asks for a clean path from the store on every branch misses the
store that one branch reaches the read from. The rule the function has is
that one path suffices (`onePathIsEnough`). -/

/-- Report a store that the rule reports, and that no instruction that stops
is after, in its block or in a block reached from it. -/
def Prog.reportsEveryPath (prog : Prog) (b i : Nat) : Bool :=
  prog.reports b i &&
    (prog.slotsWhere Op.stops).all fun s =>
      !((s.1 == b && decide (i < s.2)) || (prog.search prog.succs (prog.succs b)).contains s.1)

theorem onePathIsEnough_wf : onePathIsEnough.wf = true := by decide

/-- **Asking for every path to be clean is incomplete.** In `onePathIsEnough`
a run reads the store's zero with no code in between, and the rule is silent. -/
theorem every_path_clean_incomplete :
    onePathIsEnough.wf = true ∧
    (∃ rd ps s, onePathIsEnough.opAt rd = .read ∧ Along onePathIsEnough (0, 0) ps rd ∧
      Runs onePathIsEnough ps St.init s ∧ s.reads (0, 2)) ∧
    onePathIsEnough.reportsEveryPath 0 2 = false := by
  refine ⟨onePathIsEnough_wf, ?_, by decide⟩
  obtain ⟨rd, ps, hrd, hps, s, hs, hr⟩ :=
    (onePathIsEnough.reports_iff onePathIsEnough_wf).mp
      (by decide : onePathIsEnough.reports 0 2 = true)
  exact ⟨rd, ps, s, hrd, hps, hs, hr⟩

/-! ## A variable declared in a loop (issue #62)

Where `r` is declared in a loop body, the allocation is in the loop, and each
round has a variable of its own. `for { var r; r = zero; holder.p = &r;
use(r) }` stores the zero before its round's escape, and design/rules.md
lists that as not reported ("the store comes before the escape"). The rule
once took the escape that the loop brings back, which is the address of the
variable of the round before, and reported the store. `escapeBefore` now
stops at the allocation. The former rule is `Prog.reportedAnyRound`, and
`anyRound_unsound` shows a store it reports and no run reads. -/

def declaredInLoop : Prog :=
  ⟨[⟨[.plain], []⟩,
    ⟨[.alloc, .store true, .hold, .read], [0, 1]⟩]⟩

theorem declaredInLoop_wf : declaredInLoop.wf = true := by decide

theorem declaredInLoop_silent : declaredInLoop.reported = [] := by decide

/-- `for { var r; holder.p = &r; r = zero; use(r) }`: the round's own escape
comes before the store. -/
def holdThenZeroInLoop : Prog :=
  ⟨[⟨[.plain], []⟩,
    ⟨[.alloc, .hold, .store true, .read], [0, 1]⟩]⟩

theorem holdThenZeroInLoop_reported : holdThenZeroInLoop.reported = [(1, 2)] := by decide

/-- The former `escapeBefore`, which counts an escape from which the store's
block is reached, whatever allocation is on the way. -/
def Prog.escapeBeforeAnyRound (prog : Prog) (b i : Nat) : Bool :=
  (prog.slotsWhere Op.escapes).any fun e =>
    (e.1 == b && decide (e.2 < i)) || (prog.search prog.succs (prog.succs e.1)).contains b

def Prog.reportedAnyRound (prog : Prog) : List Slot :=
  (prog.slotsWhere fun o => o == .store true).filter fun s =>
    prog.readStores.contains s && prog.escapeBeforeAnyRound s.1 s.2

theorem declaredInLoop_reportedAnyRound : declaredInLoop.reportedAnyRound = [(1, 1)] := by
  decide

/-- An invariant of a run, shown step by step. -/
theorem along_inv {prog : Prog} (J : Slot → St → Prop)
    (hstep : ∀ p p' s s1, Next prog p p' → Exec p (prog.opAt p) s s1 → J p s → J p' s1) :
    ∀ (ps : List Slot) (p q : Slot) (s s' : St),
      Along prog p ps q → Runs prog ps s s' → J p s → J q s'
  | [], p, q, s, s', ha, hr, hj => by
    cases ha
    cases hr
    exact hj
  | _ :: ps, p, q, s, s', ha, hr, hj => by
    cases ha with
    | cons hn ha' =>
      cases hr with
      | cons hx hr' => exact along_inv J hstep ps _ q _ s' ha' hr' (hstep _ _ _ _ hn hx hj)

theorem declaredInLoop_len (b : Nat) :
    declaredInLoop.len b = if b = 0 then 1 else if b = 1 then 4 else 0 := by
  rcases b with _ | _ | b <;> simp [Prog.len, Prog.ops, declaredInLoop]

theorem declaredInLoop_preds (c b : Nat) (h : b ∈ declaredInLoop.preds c) :
    (c = 1 ∧ (b = 0 ∨ b = 1)) := by
  rcases c with _ | _ | c <;> simp [Prog.preds, declaredInLoop] at h
  · simpa using h

/-- **In the loop, the escape comes after the store, in every run.** Each
round allocates `r` again, so the address that the round before took out is
the address of another variable. -/
theorem declaredInLoop_store_first :
    ∀ ps p s, Along declaredInLoop (0, 0) ps p → Runs declaredInLoop ps St.init s →
      s.src = some (1, 1) → s.srcOut = false := by
  intro ps p s ha hr
  have key := along_inv (prog := declaredInLoop)
    (fun p s => (p = (1, 1) → s.out = false) ∧ (s.src = some (1, 1) → s.srcOut = false))
    ?_ ps (0, 0) p St.init s ha hr ⟨by simp, by simp [St.init]⟩
  · exact key.2
  · intro p p' s s1 hn hx ⟨h1, h2⟩
    cases hn with
    | @inBlock b i hi =>
      rw [declaredInLoop_len] at hi
      by_cases hb0 : b = 0
      · subst hb0
        have : i = 0 := by simp at hi; omega
        subst this
        have hop : declaredInLoop.opAt (0, 0) = .plain := rfl
        rw [hop] at hx
        cases hx
        exact ⟨by simp, h2⟩
      · by_cases hb1 : b = 1
        · subst hb1
          simp at hi
          rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
          · have hop : declaredInLoop.opAt (1, 0) = .alloc := rfl
            rw [hop] at hx
            cases hx
            exact ⟨by simp [St.init], by simp [St.init]⟩
          · have hop : declaredInLoop.opAt (1, 1) = .store true := rfl
            rw [hop] at hx
            cases hx
            exact ⟨by simp, fun _ => h1 rfl⟩
          · have hop : declaredInLoop.opAt (1, 2) = .hold := rfl
            rw [hop] at hx
            cases hx
            exact ⟨by simp, h2⟩
          · have hop : declaredInLoop.opAt (1, 3) = .read := rfl
            rw [hop] at hx
            cases hx
            exact ⟨by simp, h2⟩
        · simp [hb0, hb1] at hi
    | @jump b c hp =>
      obtain ⟨rfl, hb⟩ := declaredInLoop_preds c b hp
      have hnotp : ((1, 0) : Slot) ≠ (1, 1) := by simp
      rcases hb with rfl | rfl
      · have hop : declaredInLoop.opAt (0, declaredInLoop.len 0) = .plain := Prog.opAt_end _ _
        rw [hop] at hx
        cases hx
        exact ⟨fun h => absurd h hnotp, h2⟩
      · have hop : declaredInLoop.opAt (1, declaredInLoop.len 1) = .plain := Prog.opAt_end _ _
        rw [hop] at hx
        cases hx
        exact ⟨fun h => absurd h hnotp, h2⟩

/-- **Counting the escape of any round is unsound.** The former rule reports
the store of `declaredInLoop`, a program that passes `wf`, and no run reads
the store with the address out. -/
theorem anyRound_unsound :
    declaredInLoop.reportedAnyRound = [(1, 1)] ∧ declaredInLoop.wf = true ∧
    ∀ rd ps s, declaredInLoop.opAt rd = .read → Along declaredInLoop (0, 0) ps rd →
      Runs declaredInLoop ps St.init s → ¬ s.reads (1, 1) := by
  refine ⟨declaredInLoop_reportedAnyRound, declaredInLoop_wf, ?_⟩
  intro rd ps s _ ha hr ⟨_, h2, h3, _⟩
  have := declaredInLoop_store_first ps rd s ha hr h2
  rw [this] at h3
  exact Bool.noConfusion h3

end Molint.ResultZeroEscape
