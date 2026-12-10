import Molint.NilValue.Model

/-!
# The rule: `Tracer.Is` for the nil tracer

A port of `Is` and `phi` in internal/flow/tracer.go, for values that are
constants, φ-nodes and values from outside. The loads of variables that SSA
does not lift (`Tracer.load`) and the conversions (`ssa.ChangeType`) are not
in this slice.

`Is` first reads the check at the site: a value checked non-nil is not nil,
and one checked nil is, whatever it is. Then the constant nil is nil, an
`&T{}` and a value from outside are not, and a φ-node is nil when one of its
edges brings a nil value, each edge judged at its own check.

The Go code keeps `visiting`, the φ-nodes being judged: a cycle back to one
is taken as not nil, since going round a loop brings only what the other
edges bring. `visiting` here is `vis`, the stack. Go also keeps `decided`,
the φ-nodes already judged, and `assumed`, which tells when a negative
answer rests on a cycle. They only avoid judging a φ-node twice: a nil φ-node
is nil whatever was assumed, and a non-nil one is kept only when no cycle was
assumed on the way. So the port leaves them out, and the differential test
holds the Go code, memo included, to this port on every generated function,
with a tracer shared across the returns of a function as in `checkReturnNil`.

`fuel` bounds the depth in place of the termination argument. `Prog.fuel`
gives enough, which `Prog.reports_complete` uses, and the soundness theorem
holds for any fuel.
-/

namespace Molint.NilValue

/-- `Is` for the nil tracer: whether `v` is a nil value, where the checks
at its site say `c`. `vis` holds the φ-nodes being judged. -/
def Prog.isNilGo (prog : Prog) : Nat → List Nat → Val → Check → Bool
  | 0, _, _, _ => false
  | fuel + 1, vis, v, c =>
    match c with
    | .notNil => false
    | .isNil => true
    | .absent =>
      match v with
      | .nilC => true
      | .lit => false
      | .out => false
      | .phi id =>
        if id ∈ vis then false
        else
          match prog.phis[id]? with
          | none => false
          | some ph => ph.ops.any fun op => prog.isNilGo fuel (id :: vis) op.val op.check

/-- Enough depth: each φ-node judged on the way down is a new one. -/
def Prog.fuel (prog : Prog) : Nat := prog.phis.length + 2

/-- What `return-nil` (and the other rules that read a nil value) says of
the use of `prog`: the value judged at the site, where `retCheck` is what
the branches on the way say. -/
def Prog.reports (prog : Prog) : Bool :=
  prog.isNilGo prog.fuel [] prog.retV prog.retCheck

end Molint.NilValue
