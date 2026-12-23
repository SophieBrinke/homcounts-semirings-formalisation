import Lax190964.LatticeSemirings
import Lax382186.HomomorphismCounts

/-!
---
title: Lattice homomorphism indistinguishability via Boolean images
type: lemma
---
**Lemma 6.10.** Let $\mathcal L$ be a lattice semiring, let $G, H$ be
$\mathcal L$-graphs, and let $\mathcal L_{\mathrm{sub}}$ be a sublattice of
$\mathcal L$ such that $\mathrm{img}(\pi_G) \cup \mathrm{img}(\pi_H) \cup \{0,
1\} \subseteq \mathcal L_{\mathrm{sub}}$. Then $G \equiv^{\mathcal L} H$ if,
and only if, $f(G) \equiv^{\mathbb B} f(H)$ for all semiring homomorphisms
$f \colon \mathcal L_{\mathrm{sub}} \to \mathbb B$.

# Formalization notes

A sublattice containing $0$ and $1$ is represented by a lattice semiring
`LatticeSemiring L₀` with an injective semiring homomorphism
`ι : LatticeSemiring L₀ →+* LatticeSemiring L` (its image is such a
sublattice, and every such sublattice arises this way). The graphs whose
annotations lie in the sublattice are the images `G.map ι`, `H.map ι` of
`L₀`-graphs `G`, `H`, and $f(G)$ is `G.map f`.
-/

namespace Lax190964.LatticeHomEquivalence

open Lax382186.SGraphs Lax382186.HomomorphismCounts Lax190964.LatticeSemirings

/-- `G ≡^𝓛 H` iff all Boolean images over the sublattice are
`≡^𝔹`-equivalent. -/
axiom homEquiv_iff {L L₀ : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    [DistribLattice L₀] [BoundedOrder L₀] [Nontrivial L₀]
    (ι : LatticeSemiring L₀ →+* LatticeSemiring L) (hι : Function.Injective ι)
    (G H : SGraph (LatticeSemiring L₀)) :
    HomEquiv (LatticeSemiring L) (G.map ι) (H.map ι) ↔
      ∀ f : LatticeSemiring L₀ →+* Boolean, HomEquiv Boolean (G.map f) (H.map f)

end Lax190964.LatticeHomEquivalence
