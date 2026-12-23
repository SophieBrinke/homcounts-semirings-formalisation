import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Preservation between lattice semirings under weak closure
type: theorem
---
**Theorem 6.15.** Let $\mathcal L, \mathcal L'$ be lattice semirings,
$h \colon \mathcal L \to \mathcal L'$ a surjective homomorphism, and
$\mathcal C$ an $\mathcal L$-class such that $(\mathcal C, h)$ satisfies the
weak closure condition. Then any reduced $\mathcal L$-query algorithm that
recognises $\mathcal C$ is preserved by $h$.
-/

namespace Lax190964.LatticeWeakPreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Between lattice semirings, the weak closure condition suffices for
preservation. -/
axiom preserves {L L' : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    [DistribLattice L'] [BoundedOrder L'] [Nontrivial L']
    (h : LatticeSemiring L →+* LatticeSemiring L') (hs : Function.Surjective h)
    (C : Set (SGraph (LatticeSemiring L))) (hC : WeakClosure h C)
    (A : QueryAlgorithm (LatticeSemiring L)) (hA : A.Reduced) (hAC : A.Recognises C) :
    A.Preserves h

end Lax190964.LatticeWeakPreservation
