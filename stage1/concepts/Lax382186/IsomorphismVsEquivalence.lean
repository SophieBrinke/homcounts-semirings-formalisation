import Lax382186.FirstOrderLogic
import Lax382186.SemiringProperties

/-!
---
title: First-order equivalence versus isomorphism of semiring-annotated graphs
type: corollary
---
Let $S$ be a commutative semiring.
1. If $S$ is cancellative and torsion-free, then on the class of all
   $S$-graphs, equivalence in $\mathrm{FO}$ with $S$-semantics is the same as
   isomorphism if, and only if, $S$ has the multiset power sum property.
2. Without any assumption on $S$, equivalence in existential positive
   $\mathrm{FO}$ with $S$-semantics coincides with isomorphism if, and only
   if, $S$ has the multiset power sum property.

This is Corollary 1.2.
-/

namespace Lax382186.IsomorphismVsEquivalence

open Lax382186.SGraphs Lax382186.FirstOrderLogic Lax382186.SemiringProperties

variable {S : Type} [CommSemiring S] [Nontrivial S]

/-- Item 1. -/
axiom fo_equivalent_iff_isomorphic (hc : Cancellative S) (ht : TorsionFree S) :
    (∀ G H : SGraph S, LogicallyEquivalent S (fun _ => True) G H ↔ G.Isomorphic H) ↔
      MultisetPowerSumProperty S

/-- Item 2. -/
axiom existentialPositive_equivalent_iff_isomorphic :
    (∀ G H : SGraph S,
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive) G H ↔ G.Isomorphic H) ↔
      MultisetPowerSumProperty S

end Lax382186.IsomorphismVsEquivalence
