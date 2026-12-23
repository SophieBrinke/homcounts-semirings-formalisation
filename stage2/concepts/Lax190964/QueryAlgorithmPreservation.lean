import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Preservation of homomorphism query algorithms (main theorem)
type: theorem
---
**Theorem 1.3.** Let $S$ be an arbitrary commutative semiring, $S'$ a
lattice semiring, and $h \colon S \to S'$ a surjective semiring
homomorphism. Let $(\mathcal F, X)$ be a reduced $S$-query algorithm that
recognises a class $\mathcal C$ of $S$-graphs. If $\mathcal C$ is
$\sim_h$-closed, where $G \sim_h H \iff h(G) \equiv^{S'} h(H)$, then $h$
preserves the query algorithm, that is, $(\mathcal F, h(X))$ recognises the
class $h(\mathcal C)$.

# Formalization notes

$\sim_h$-closure of $\mathcal C$ is the strong closure condition
`StrongClosure h C`. The lattice semiring is `LatticeSemiring L` for a
nontrivial bounded distributive lattice `L`.
-/

namespace Lax190964.QueryAlgorithmPreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Theorem 1.3. -/
axiom preserves {S : Type} [CommSemiring S] [Nontrivial S]
    {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (h : S →+* LatticeSemiring L) (hs : Function.Surjective h)
    (A : QueryAlgorithm S) (hA : A.Reduced) (C : Set (SGraph S)) (hAC : A.Recognises C)
    (hC : StrongClosure h C) : A.Preserves h

end Lax190964.QueryAlgorithmPreservation
