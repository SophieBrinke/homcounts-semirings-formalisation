import Lax382186.HomomorphismCounts
import Lax382186.SemiringProperties

/-!
---
title: Lovász' theorem over semirings
type: theorem
---
Let $S$ be a commutative semiring.
1. If $\equiv^S$ coincides with isomorphism on the class of all $S$-graphs,
   then $S$ has the multiset power sum property (Proposition 5.1).
2. $\equiv^S$ coincides with isomorphism on the class of all $S$-graphs if,
   and only if, $S$ has the multiset power sum property (Theorem 5.2).
-/

namespace Lax382186.LovaszTheorem

open Lax382186.SGraphs Lax382186.HomomorphismCounts Lax382186.SemiringProperties

variable {S : Type} [CommSemiring S] [Nontrivial S]

/-- Proposition 5.1. -/
axiom powerSumProperty_of_homEquiv_iff_isomorphic
    (h : ∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) :
    MultisetPowerSumProperty S

/-- Theorem 5.2. -/
axiom homEquiv_iff_isomorphic_iff :
    (∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) ↔ MultisetPowerSumProperty S

end Lax382186.LovaszTheorem
