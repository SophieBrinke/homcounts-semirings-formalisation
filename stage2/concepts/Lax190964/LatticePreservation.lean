import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Preservation of query algorithms into lattice semirings
type: theorem
---
**Theorem 6.11.** Let $S$ be an arbitrary semiring, $\mathcal L$ a lattice
semiring, and $h \colon S \to \mathcal L$ a surjective semiring
homomorphism. Let $\mathcal C$ be an $S$-class such that $(\mathcal C, h)$
satisfies the strong closure condition. Then any reduced $S$-query
algorithm that recognises $\mathcal C$ is preserved by $h$.
-/

namespace Lax190964.LatticePreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Under the strong closure condition, a surjective homomorphism onto a
lattice semiring preserves every reduced query algorithm for the class. -/
axiom preserves {S : Type} [CommSemiring S] [Nontrivial S]
    {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (h : S →+* LatticeSemiring L) (hs : Function.Surjective h)
    (C : Set (SGraph S)) (hC : StrongClosure h C)
    (A : QueryAlgorithm S) (hA : A.Reduced) (hAC : A.Recognises C) :
    A.Preserves h

end Lax190964.LatticePreservation
