import Molint.LocalStore.Counter

/-!
# What the rule reports and keeps: one program for each shape

The former FSL specs `local_store*` listed programs as `reachable`: a shape
of function that the rule must report or must keep silent on, so that no
proof of a claim was vacuous. Each is a theorem here, on a program of the
model. A program that the rule keeps silent on is shown to load nil in no run
by `Prog.reports_complete`, and one it reports is shown to load nil by an
explicit run.

| Shape | Theorem |
| --- | --- |
| a literal that only loads the variable keeps it followed | `load_only_capture_followed` |
| a literal that stores into it does not | `deferred_store_not_followed` |
| every arm stores `&T{}`: the `Alloc`'s nil is killed | `arms_kill_entry` |
| the same arms in a loop that may run no round: it reaches | `loop_lets_entry_reach` |
| a store before the load kills the nil that reaches the block | `overwrite_before_load` |
| a nil from an arm that is not the last in the text | `last_store_incomplete` (`Counter.lean`) |
-/

namespace Molint.LocalStore

open Molint.Pairing (Check PV)

/-- `var p *T; defer func() { log(p) }(); if c { p = x }; return` -/
def captureProg : Prog where
  blocks := [⟨[], [.alloc]⟩, ⟨[0], [.store .out .absent]⟩, ⟨[0, 1], [.hold .keeps]⟩]
  ret := 2
  pos := 1
  escape := .loadsOnly

/-- **A literal that only loads the variable keeps it followed**, so a nil that
reaches the load is reported, and a run loads it. -/
theorem load_only_capture_followed :
    captureProg.wf = true ∧ captureProg.reports = true ∧ ∃ path, captureProg.Returns path := by
  refine ⟨by decide, by decide, [2, 0], ?_, rfl, .nilC, by decide, rfl⟩
  exact .next .start (by decide)

/-- **A literal that stores into the variable does not**: `p = nil;
defer func() { p = def }(); return` is silent, and no run loads nil. -/
theorem deferred_store_not_followed :
    (escProg .storesInto).wf = true ∧ (escProg .storesInto).reports = false ∧
      ∀ path, ¬ (escProg .storesInto).Returns path :=
  ⟨by decide, (escape_unsound .storesInto rfl).2.1, (escape_unsound .storesInto rfl).2.2⟩

/-- Three arms that each store `&T{}`, then the load. -/
def armsProg : Prog where
  blocks := [⟨[], [.alloc]⟩, ⟨[0], [.store .built .absent]⟩, ⟨[0], [.store .built .absent]⟩,
    ⟨[0], [.store .built .absent]⟩, ⟨[1, 2, 3], []⟩]
  ret := 4
  pos := 0
  escape := .noEscape

/-- **Every arm stores `&T{}`, with no loop**: the nil of the `Alloc` does not
reach, and no run loads nil. -/
theorem arms_kill_entry :
    armsProg.wf = true ∧ armsProg.reports = false ∧ ∀ path, ¬ armsProg.Returns path :=
  ⟨by decide, by decide, fun _ h => by
    have := Prog.reports_complete (prog := armsProg) (by decide) (by decide) h
    simp_all [show armsProg.reports = false from by decide]⟩

/-- The same three arms in a loop: `for cond() { switch ... }; return`. -/
def loopArmsProg : Prog where
  blocks := [⟨[], [.alloc]⟩, ⟨[0, 2, 3, 4], []⟩, ⟨[1], [.store .built .absent]⟩,
    ⟨[1], [.store .built .absent]⟩, ⟨[1], [.store .built .absent]⟩, ⟨[1], []⟩]
  ret := 5
  pos := 0
  escape := .noEscape

/-- **The same arms in a loop that may run no round**: the nil of the `Alloc`
reaches the load, and the run that skips the loop loads it. -/
theorem loop_lets_entry_reach :
    loopArmsProg.wf = true ∧ loopArmsProg.reports = true ∧ ∃ path, loopArmsProg.Returns path := by
  refine ⟨by decide, by decide, [5, 1, 0], ?_, rfl, .nilC, by decide, rfl⟩
  exact .next (.next .start (by decide)) (by decide)

/-- A loop that stores nil in an arm, then `p = &T{}` before the load. -/
def overwriteProg : Prog where
  blocks := [⟨[], [.alloc]⟩, ⟨[0, 2], []⟩, ⟨[1], [.store .nilC .absent]⟩,
    ⟨[1], [.store .built .absent]⟩]
  ret := 3
  pos := 1
  escape := .loadsOnly

/-- **A store before the load kills the nil that reaches its block**: the nil
reaches the loop's exit, and the rule is silent, as is every run. -/
theorem overwrite_before_load :
    overwriteProg.wf = true ∧ overwriteProg.reports = false ∧
      ∀ path, ¬ overwriteProg.Returns path :=
  ⟨by decide, by decide, fun _ h => by
    have := Prog.reports_complete (prog := overwriteProg) (by decide) (by decide) h
    simp_all [show overwriteProg.reports = false from by decide]⟩

end Molint.LocalStore
