import Lax190964.LatticeSemirings
import Lax190964.PatternHomomorphisms
import Lax190964.QueryAlgorithms

/-!
---
title: Homomorphisms between patterns bound lattice homomorphism counts
type: lemma
---
**Lemma 6.14.** Let $\mathcal L$ be a lattice semiring, and $F, F'$ pattern
graphs. If $F$ maps homomorphically into $F'$, then $\hom_{\mathcal L}(F, G)
\geq \hom_{\mathcal L}(F', G)$ for all $\mathcal L$-graphs $G$, with respect
to the lattice order. In particular, if $((F_1, \dots, F_k), X)$ is a reduced
$\mathcal L$-query algorithm and $F_i$ maps homomorphically into $F_j$, then
$t_i \geq t_j$ for every $\bar t \in X$.
-/

namespace Lax190964.PatternDependencies

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms
  Lax190964.PatternHomomorphisms

/-- If `F` maps into `F'`, then `hom(F', G) ≤ hom(F, G)`. -/
axiom hom_le_of_mapsInto {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    {F F' : Pattern} (hFF' : MapsInto F F') (G : SGraph (LatticeSemiring L)) :
    hom F' G ≤ hom F G

/-- In a reduced query algorithm, if `F_i` maps into `F_j`, then
`t_j ≤ t_i` for every accepted tuple `t`. -/
axiom le_of_mapsInto {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (A : QueryAlgorithm (LatticeSemiring L)) (hA : A.Reduced) {i j : Fin A.k}
    (hij : MapsInto (A.F i) (A.F j)) {t : Fin A.k → LatticeSemiring L} (ht : t ∈ A.X) :
    t j ≤ t i

end Lax190964.PatternDependencies
