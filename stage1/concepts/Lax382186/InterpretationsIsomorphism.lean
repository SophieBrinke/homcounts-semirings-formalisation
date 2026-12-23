import Lax382186.Interpretations
import Lax382186.SemiringProperties

/-!
---
title: First-order equivalence versus isomorphism of semiring interpretations
type: theorem
---
Let $S$ be a cancellative and torsion-free commutative semiring and $\tau$
a non-empty finite relational vocabulary. The following are equivalent.
1. $S$ has the multiset power sum property.
2. For all finite model-defining $S$-interpretations $\pi_1, \pi_2$ of
   $\tau$, $\pi_1 \equiv \pi_2$ in full first-order logic if, and only
   if, $\pi_1$ and $\pi_2$ are isomorphic.

This is Theorem D.3.
-/

namespace Lax382186.InterpretationsIsomorphism

open Lax382186.Interpretations Lax382186.SemiringProperties

/-- Theorem D.3. -/
axiom powerSumProperty_iff {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) (τ : Vocabulary) (hτ : Nonempty τ.Sym) :
    MultisetPowerSumProperty S ↔
      ∀ (I J : Interpretation S τ), I.ModelDefining → J.ModelDefining →
        (Equivalent I J ↔ I.Isomorphic J)

end Lax382186.InterpretationsIsomorphism
