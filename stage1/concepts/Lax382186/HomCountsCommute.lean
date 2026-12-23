import Lax382186.HomomorphismCounts

/-!
---
title: Homomorphism counts commute with semiring homomorphisms
type: proposition
---
Let $h \colon S \to S'$ be a homomorphism of commutative semirings and $G$
an $S$-graph. For every pattern graph $F$,
$$\hom_{S'}(F, h(G)) = h(\hom_S(F, G)),$$
where $h(G)$ is obtained from $G$ by applying $h$ to every annotation.
This is Proposition 2.5.
-/

namespace Lax382186.HomCountsCommute

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

/-- `hom_{S'}(F, h(G)) = h(hom_S(F, G))`. -/
axiom hom_map {S S' : Type} [CommSemiring S] [CommSemiring S'] (h : S →+* S')
    (G : SGraph S) (F : Pattern) :
    hom F (G.map h) = h (hom F G)

end Lax382186.HomCountsCommute
