import Mathlib.Algebra.Ring.Defs
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Nat

/-!
---
title: Lattice semirings and the Boolean semiring
type: definition
---
A *lattice semiring* $\mathcal L = (L, \sqcup, \sqcap, 0, 1)$ is the
semiring induced by a bounded distributive lattice $L$: addition is the
join $\sqcup$, multiplication is the meet $\sqcap$, $0$ is the least and $1$
the greatest element. Its *lattice order* $\leq$ is the order of $L$.

The *Boolean semiring* $\mathbb B = (\{0, 1\}, \vee, \wedge, 0, 1)$ is the
lattice semiring of the two-element lattice $0 < 1$.

As everywhere in the paper, semirings satisfy $0 \neq 1$, so the lattice
has at least two elements.

# Formalization notes

`LatticeSemiring L` is a copy of the type `L` that carries the semiring
structure described above; it keeps the lattice structure of `L`, so `≤`,
`⊔`, `⊓`, `⊥`, `⊤` on it are those of `L`, and `+ = ⊔`, `* = ⊓`,
`0 = ⊥`, `1 = ⊤` hold by definition. A separate type is needed because
Mathlib already equips some lattices with a different semiring structure:
on `Bool` its addition is exclusive or. The Boolean semiring is
`LatticeSemiring Bool`, with `false < true`. Statements about a lattice
semiring quantify over a nontrivial bounded distributive lattice `L`.
-/

namespace Lax190964.LatticeSemirings

/-- The semiring `(L, ⊔, ⊓, ⊥, ⊤)` of a bounded distributive lattice `L`. -/
def LatticeSemiring (L : Type) : Type := L

namespace LatticeSemiring

variable {L : Type} [DistribLattice L] [BoundedOrder L]

instance : DistribLattice (LatticeSemiring L) := inferInstanceAs (DistribLattice L)

instance : BoundedOrder (LatticeSemiring L) := inferInstanceAs (BoundedOrder L)

instance [h : Nontrivial L] : Nontrivial (LatticeSemiring L) := h

instance : Zero (LatticeSemiring L) := ⟨(⊥ : L)⟩

instance : One (LatticeSemiring L) := ⟨(⊤ : L)⟩

instance : Add (LatticeSemiring L) := ⟨fun a b => (a ⊔ b : L)⟩

instance : Mul (LatticeSemiring L) := ⟨fun a b => (a ⊓ b : L)⟩

instance : CommSemiring (LatticeSemiring L) where
  add_assoc := sup_assoc (α := L)
  zero_add := bot_sup_eq (α := L)
  add_zero := sup_bot_eq (α := L)
  add_comm := sup_comm (α := L)
  mul_assoc := inf_assoc (α := L)
  one_mul := top_inf_eq (α := L)
  mul_one := inf_top_eq (α := L)
  mul_comm := inf_comm (α := L)
  left_distrib := inf_sup_left (α := L)
  right_distrib := inf_sup_right (α := L)
  zero_mul := bot_inf_eq (α := L)
  mul_zero := inf_bot_eq (α := L)
  nsmul := nsmulRec

end LatticeSemiring

/-- The Boolean semiring `𝔹 = ({0, 1}, ∨, ∧, 0, 1)`. -/
abbrev Boolean : Type := LatticeSemiring Bool

end Lax190964.LatticeSemirings
