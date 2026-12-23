import Lax190964.LatticeSemirings
import Lax382186.HomomorphismCounts

/-!
---
title: Homomorphism counts into lattice semirings are monotone
type: lemma
---
**Lemma 6.13.** Let $\mathcal L$ be a lattice semiring, and $G, H$
$\mathcal L$-graphs, along with a bijection $f \colon V(G) \to V(H)$ such
that $\pi_G(u, v) \leq \pi_H(f(u), f(v))$ for all $u, v \in V(G)$. Then, for
any pattern graph $F$, $\hom_{\mathcal L}(F, G) \leq \hom_{\mathcal L}(F, H)$.

# Formalization notes

$\leq$ is the lattice order of the bounded distributive lattice `L`.
-/

namespace Lax190964.Monotonicity

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings

/-- Raising annotations along a bijection raises all homomorphism counts. -/
axiom hom_le {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (G H : SGraph (LatticeSemiring L)) (f : G.V ≃ H.V)
    (hf : ∀ u v, G.π u v ≤ H.π (f u) (f v)) (F : Pattern) :
    hom F G ≤ hom F H

end Lax190964.Monotonicity
