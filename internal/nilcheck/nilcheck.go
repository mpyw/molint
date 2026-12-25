// Package nilcheck reads what the branches above a point say about a value
// being nil.
//
// A value compared with nil by an if is known on each edge the if leaves by.
// A struct compared with its zero value counts the same way, so that "nil"
// here means the zero constant of the value's type.
// It stays known in every block that edge dominates, since an SSA value never
// changes: a use of the value is dominated by its definition, so no path
// defines it again between the check and the use.
package nilcheck

import (
	"go/token"

	"golang.org/x/tools/go/ssa"
)

// State is what is known about a value being nil.
type State int

const (
	// Unknown means no check on the way says anything. It is the zero value,
	// so a caller that switches on Nil and NonNil falls through to it.
	Unknown State = iota
	// Nil means the value was checked to be nil.
	Nil
	// NonNil means the value was checked not to be nil.
	NonNil
)

// At is what the checks on every path to the start of b say about v.
func At(v ssa.Value, b *ssa.BasicBlock) State {
	// Every path to b enters each block that dominates b, and first enters
	// it by its one way in.
	for s := b; s != nil; s = s.Idom() {
		if from := wayIn(s); from != nil {
			if st := branch(v, from, s); st != Unknown {
				return st
			}
		}
	}
	return Unknown
}

// wayIn is the predecessor that every path to b first enters b from, or nil
// when there are several. An edge from a block that b dominates is not
// counted: a path takes it only after it was in b. Such an edge comes back to
// the header of a loop. A check right before a loop leads straight to the
// header, since go/ssa drops the empty block between them (#79).
func wayIn(b *ssa.BasicBlock) *ssa.BasicBlock {
	var in *ssa.BasicBlock
	for _, p := range b.Preds {
		if b.Dominates(p) {
			continue
		}
		if in != nil {
			return nil
		}
		in = p
	}
	return in
}

// OnEdge is what is known about v on the edge from `from` to `to`: what the
// branch ending `from` says, or else what holds at the start of `from`.
func OnEdge(v ssa.Value, from, to *ssa.BasicBlock) State {
	if st := branch(v, from, to); st != Unknown {
		return st
	}
	return At(v, from)
}

// branch is what the if ending `from` says about v when it leaves to `to`.
func branch(v ssa.Value, from, to *ssa.BasicBlock) State {
	br, ok := from.Instrs[len(from.Instrs)-1].(*ssa.If)
	// An if whose edges both lead to one block says nothing about which was taken.
	if !ok || from.Succs[0] == from.Succs[1] {
		return Unknown
	}
	cmp, ok := br.Cond.(*ssa.BinOp)
	if !ok || (cmp.Op != token.EQL && cmp.Op != token.NEQ) {
		return Unknown
	}
	if (cmp.X != v || !isNil(cmp.Y)) && (cmp.Y != v || !isNil(cmp.X)) {
		return Unknown
	}
	if (cmp.Op == token.EQL) == (to == from.Succs[0]) {
		return Nil
	}
	return NonNil
}

// isNil reports whether v is the zero constant: nil, or the zero value of a
// struct.
func isNil(v ssa.Value) bool {
	c, ok := v.(*ssa.Const)
	return ok && c.Value == nil
}
