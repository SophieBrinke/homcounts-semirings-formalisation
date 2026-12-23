import Lax382186.SemiringProperties

/-!
---
title: Two-element witnesses for the failure of the multiset power sum property
type: lemma
---
Let $S$ be a cancellative and torsion-free commutative semiring that does
not have the multiset power sum property. Then there are two distinct
multisets $\{\!\{x_1, x_2\}\!\}$ and $\{\!\{y_1, y_2\}\!\}$ of non-zero
elements of $S$ such that
$$x_1^k + x_2^k = y_1^k + y_2^k \qquad\text{for all } k \geq 1.$$
This is Lemma D.2.
-/

namespace Lax382186.TwoElementWitness

open Lax382186.SemiringProperties

/-- The failure of the multiset power sum property is witnessed by two
multisets of two non-zero elements each. -/
axiom exists_witness {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) (h : ¬ MultisetPowerSumProperty S) :
    ∃ x₁ x₂ y₁ y₂ : S, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      ({x₁, x₂} : Multiset S) ≠ {y₁, y₂} ∧
      ∀ k : ℕ, 1 ≤ k → x₁ ^ k + x₂ ^ k = y₁ ^ k + y₂ ^ k

end Lax382186.TwoElementWitness
