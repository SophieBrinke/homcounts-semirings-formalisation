import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Preservation under right-invertible homomorphisms
type: proposition
---
**Proposition 6.7.** Let $h \colon S \to S'$ be a surjective semiring
homomorphism. Assume that $h$ has a right inverse semiring homomorphism
$g \colon S' \to S$, that is, $h \circ g = \mathrm{id}_{S'}$. Let
$\mathcal C$ be a class of $S$-graphs such that $(\mathcal C, h)$ satisfies
the strong closure condition. Then $h$ preserves every reduced $S$-query
algorithm that recognises $\mathcal C$.
-/

namespace Lax190964.RightInversePreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- A surjective `h` with a right inverse homomorphism preserves every
reduced query algorithm for a strongly closed class. -/
axiom preserves {S S' : Type} [CommSemiring S] [Nontrivial S] [CommSemiring S']
    [Nontrivial S'] (h : S →+* S') (hs : Function.Surjective h) (g : S' →+* S)
    (hg : h.comp g = RingHom.id S') (C : Set (SGraph S)) (hC : StrongClosure h C)
    (A : QueryAlgorithm S) (hA : A.Reduced) (hAC : A.Recognises C) :
    A.Preserves h

end Lax190964.RightInversePreservation
