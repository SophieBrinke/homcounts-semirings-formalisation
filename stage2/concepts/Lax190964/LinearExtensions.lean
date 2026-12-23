import Mathlib.Data.Finite.Defs
import Mathlib.Order.BoundedOrder.Basic
import Mathlib.Order.Lattice

/-!
---
title: Linear extensions with a prescribed element above its non-upper bounds
type: lemma
---
**Lemma 6.12.** Let $\mathcal L$ be a finite lattice semiring. For any
$s \in \mathcal L$, there is a linear extension $\preceq$ of the lattice
order $\leq$ such that $t \preceq s$ for all $t \not\geq s$.

A *linear extension* of $\leq$ is a linear order $\preceq$ on the same set
with $a \preceq b$ whenever $a \leq b$.

# Formalization notes

The lattice semiring is that of the finite, nontrivial bounded
distributive lattice `L`, whose order is the lattice order. The linear
order $\preceq$ is a relation `r` that is reflexive, transitive,
antisymmetric and total.
-/

namespace Lax190964.LinearExtensions

/-- A linear extension of `≤` in which every `t` with `¬ s ≤ t` lies
below `s`. -/
axiom exists_linearExtension {L : Type} [DistribLattice L] [BoundedOrder L]
    [Nontrivial L] [Finite L] (s : L) :
    ∃ r : L → L → Prop,
      (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a) ∧
      (∀ a b, a ≤ b → r a b) ∧ ∀ t, ¬ s ≤ t → r t s

end Lax190964.LinearExtensions
