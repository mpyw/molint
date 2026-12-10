import Molint.NilValue.Model

/-!
# The rule: `Tracer.Is`

A port of `Is` and `phi` in internal/flow/tracer.go, for values that are
constants, φ-nodes and values from outside. The bad constant is whatever the
tracer looks for: nil for `NilTracer`, the zero `Result` for the tracer of
`result-zero`. The loads of variables that SSA does not lift
(`Tracer.load`) and the conversions (`ssa.ChangeType`) are not in this
slice.

`Is` first reads the check at the site: a value checked `!= bad` is not bad,
and one checked `== bad` is, whatever it is. Then the bad constant is bad, a
built value and a value from outside are not, and a φ-node is bad when one of
its edges brings a bad value, each edge judged at its own check.

The Go code keeps `visiting`, the φ-nodes being judged: a cycle back to one
is taken as not bad, since going round a loop brings only what the other
edges bring. `visiting` here is `vis`, the stack. Go also keeps `decided`,
the φ-nodes already judged, and `assumed`, which tells when a negative
answer rests on a cycle. They only avoid judging a φ-node twice: a bad φ-node
is bad whatever was assumed, and a good one is kept only when no cycle was
assumed on the way. So the port leaves them out, and the differential test
holds the Go code, memo included, to this port on every generated function,
with a tracer shared across the returns of a function as in `checkReturnNil`.

`fuel` bounds the depth in place of the termination argument. `Prog.fuel`
gives enough, which `Prog.reports_complete` uses, and the soundness theorem
holds for any fuel.
-/

namespace Molint.NilValue

/-- `Is`: whether `v` is a bad value, where the checks at its site say `c`.
`vis` holds the φ-nodes being judged. -/
def Prog.isBadGo (prog : Prog) : Nat → List Nat → Val → Check → Bool
  | 0, _, _, _ => false
  | fuel + 1, vis, v, c =>
    match c with
    | .notBad => false
    | .isBad => true
    | .absent =>
      match v with
      | .bad => true
      | .built => false
      | .out => false
      | .phi id =>
        if id ∈ vis then false
        else
          match prog.phis[id]? with
          | none => false
          | some ph => ph.ops.any fun op => prog.isBadGo fuel (id :: vis) op.val op.check

/-- Enough depth: each φ-node judged on the way down is a new one. -/
def Prog.fuel (prog : Prog) : Nat := prog.phis.length + 2

/-- What a rule that reads a bad value says of the use of `prog`: the value
judged at the site, where `retCheck` is what the branches on the way say. -/
def Prog.reports (prog : Prog) : Bool :=
  prog.isBadGo prog.fuel [] prog.retV prog.retCheck

end Molint.NilValue
