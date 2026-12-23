import Lax190964.QueryAlgorithmPreservation
import Lax190964.LatticePreservation

namespace Lax190964Proofs.QueryAlgorithmPreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/--
---
conclusion: Lax190964.QueryAlgorithmPreservation.preserves
---
Theorem 1.3 is Theorem 6.11 (`LatticePreservation.preserves`), since
`∼_h`-closure of `𝒞` is the strong closure condition.
-/
theorem preserves {S : Type} [CommSemiring S] [Nontrivial S]
    {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (h : S →+* LatticeSemiring L) (hs : Function.Surjective h)
    (A : QueryAlgorithm S) (hA : A.Reduced) (C : Set (SGraph S)) (hAC : A.Recognises C)
    (hC : StrongClosure h C) : A.Preserves h :=
  Lax190964.LatticePreservation.preserves h hs C hC A hA hAC

end Lax190964Proofs.QueryAlgorithmPreservation
