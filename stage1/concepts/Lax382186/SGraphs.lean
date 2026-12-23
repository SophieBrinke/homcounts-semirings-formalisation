import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Data.Sym.Sym2

/-!
---
title: Semiring-annotated graphs
type: definition
---
Let $S$ be a commutative semiring. An *$S$-graph* $G = (V, \pi_G)$ consists of
a non-empty finite set $V$ of vertices and a symmetric edge valuation
$\pi_G \colon V \times V \to S$, that is, $\pi_G(u,v) = \pi_G(v,u)$ for all
$u, v \in V$. A valuation $0$ means that the edge is absent; loops are
allowed.

Two $S$-graphs $G$ and $H$ are *isomorphic* if there is a bijection
$g \colon V(G) \to V(H)$ with $\pi_H(g(u), g(v)) = \pi_G(u,v)$ for all
$u, v$. For a semiring homomorphism $h \colon S \to S'$, the $S'$-graph
$h(G) = (V, h \circ \pi_G)$ arises from $G$ by applying $h$ to every
annotation.

# Formalization notes

The paper requires semirings to satisfy $0 \neq 1$. Definitions in this
submission only assume `CommSemiring S`; the theorems add `Nontrivial S`
wherever the paper's convention matters.

Since $\pi_G$ is symmetric, it is also a function on unordered pairs
(`Sym2`); `SGraph.weight` is that function. It is used to evaluate the
edges of pattern graphs, which are unordered pairs.
-/

namespace Lax382186.SGraphs

/-- An `S`-graph: a non-empty finite vertex type with a symmetric
`S`-valued edge valuation. -/
structure SGraph (S : Type) [CommSemiring S] where
  /-- The vertices. -/
  V : Type
  /-- There are finitely many vertices. -/
  [finite : Finite V]
  /-- There is at least one vertex. -/
  [nonempty : Nonempty V]
  /-- The annotation `π u v` of the (possible) edge between `u` and `v`. -/
  π : V → V → S
  /-- The annotation is symmetric. -/
  symm : ∀ u v, π u v = π v u

attribute [instance] SGraph.finite SGraph.nonempty

namespace SGraph

variable {S : Type} [CommSemiring S]

/-- The annotation of an unordered pair `{u, v}` of vertices. -/
def weight (G : SGraph S) : Sym2 G.V → S :=
  Sym2.lift ⟨G.π, G.symm⟩

/-- `G` and `H` are isomorphic: some bijection of the vertices preserves
all annotations. -/
def Isomorphic (G H : SGraph S) : Prop :=
  ∃ g : G.V ≃ H.V, ∀ u v, H.π (g u) (g v) = G.π u v

/-- The image `h(G)` of an `S`-graph under a semiring homomorphism
`h : S → S'`: the same vertices, with `h` applied to every annotation. -/
def map {S' : Type} [CommSemiring S'] (h : S →+* S') (G : SGraph S) :
    SGraph S' where
  V := G.V
  π u v := h (G.π u v)
  symm u v := by rw [G.symm]

end SGraph

end Lax382186.SGraphs
