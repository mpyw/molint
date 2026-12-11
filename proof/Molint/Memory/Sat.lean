import Molint.Memory.Facts

/-!
# What the soundness proof of the memory rule carries

A pair `(p, g)` that the rule judges is read at a block `c`: the pointer
`p` and the second result `g` stand for what a run that ends in `c` gives. The
rule reports the pair only when `Sat` holds of it, and `Inv` is what the
proof keeps true of every pair the rule reaches, so that each step of the
rule can be turned into a run.

`Sat prog c p g` says that some run ends in `c`, and at the end of its trace
the pointer is a nil that the rule reports and the second result is the bad
constant. The trace is read as `Run.lean` reads it: a φ-node is the operand
of the latest visit of its block, a load is the last store before the latest
execution of that load.
-/

namespace Molint.Memory

open Molint.Pairing (Check PV SV Visit here)

/-- The pointer of a pair is a nil that the rule reports, at the end of the trace `T`. -/
def Alt.Reported (prog : Prog) (T : List TEv) (a : Alt) : Prop :=
  ∃ v, prog.evalAlt T a.ref a.check a.flag = some v ∧ v.reportable = true

/-- The pair holds at block `c`: some run ends in `c`, with the pointer a nil that the rule
reports and the second result the bad constant. -/
def Sat (prog : Prog) (c : Nat) (p : Alt) (g : SRef) : Prop :=
  ∃ path, Valid prog path ∧ here path = c ∧ Alt.Reported prog (prog.trace path) p ∧
    prog.evalS (prog.trace path) g = some .bad

/-- What the proof keeps true of a pair read at block `c`. -/
structure Inv (prog : Prog) (c : Nat) (p : Alt) (g : SRef) : Prop where
  lt : c < prog.n
  placedP : p.ref.Placed prog c
  placedS : g.Placed prog c
  coh : p.ref.coh g = true
  dead : p.ref.deadFree p.check = true
  /-- A φ-node that was checked nil is the one the flag remembers, never a load. -/
  flag : p.flag = true → p.ref.isLoad = false

end Molint.Memory
