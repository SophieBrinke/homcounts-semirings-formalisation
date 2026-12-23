import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Definability by a query algorithm does not imply the weak closure condition
type: example
---
**Example 6.5.** The weak closure condition does not follow from the
definability of a class by a query algorithm, not even for lattice
semirings: there are lattice semirings $\mathcal L, \mathcal L'$, a
surjective homomorphism $h \colon \mathcal L \to \mathcal L'$ and a reduced
$\mathcal L$-query algorithm recognising a class $\mathcal C$ such that
$h(\mathcal C)$ is not closed under $\equiv^{\mathcal L'}$.

(The paper's witness is the three-element chain $\mathcal S_3 = (\{0 <
\epsilon < 1\}, \max, \min, 0, 1)$, the homomorphism
$h \colon \mathcal S_3 \to \mathbb B$ with $h(\epsilon) = 1$, and the query
algorithm $((F_1, F_2), \{(\epsilon, 1)\})$ with $F_1$ a triangle and $F_2$ a
$5$-cycle.)

# Formalization notes

The statement asserts existence, as the example's role in the paper is to
show that such a situation occurs; the concrete witness above is the one
used in the proof. Lattice semirings are `LatticeSemiring L` for
nontrivial bounded distributive lattices `L`.
-/

namespace Lax190964.WeakClosureNotAutomatic

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Some reduced query algorithm over a lattice semiring recognises a class
`𝒞` such that `(𝒞, h)` violates the weak closure condition. -/
axiom exists_not_weakClosure :
    ∃ (L L' : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (_ : Nontrivial L)
      (_ : DistribLattice L') (_ : BoundedOrder L') (_ : Nontrivial L')
      (h : LatticeSemiring L →+* LatticeSemiring L')
      (A : QueryAlgorithm (LatticeSemiring L)),
      Function.Surjective h ∧ A.Reduced ∧ ¬ WeakClosure h A.Class

end Lax190964.WeakClosureNotAutomatic
