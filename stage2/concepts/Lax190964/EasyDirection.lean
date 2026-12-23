import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Images of recognised graphs are accepted after applying h
type: lemma
---
**Lemma 6.6.** Let $(\mathcal F, X)$ be an $S$-query algorithm defining a
class $\mathcal C$ of $S$-graphs, $h \colon S \to S'$ a semiring
homomorphism, and $\mathcal C'$ the class of $S'$-graphs defined by
$(\mathcal F, h(X))$. Then $h(\mathcal C) \subseteq \mathcal C'$.
-/

namespace Lax190964.EasyDirection

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- `h(𝒞) ⊆ 𝒞'`, where `𝒞` and `𝒞'` are recognised by `(𝓕, X)` and
`(𝓕, h(X))`. -/
axiom image_subset {S S' : Type} [CommSemiring S] [Nontrivial S] [CommSemiring S']
    [Nontrivial S'] (h : S →+* S') (A : QueryAlgorithm S) :
    image h A.Class ⊆ (A.map h).Class

end Lax190964.EasyDirection
