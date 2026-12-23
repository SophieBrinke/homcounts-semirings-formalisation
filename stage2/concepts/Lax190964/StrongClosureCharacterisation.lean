import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms

/-!
---
title: Characterisation of the strong closure condition
type: lemma
---
**Lemma 6.4.** Let $h \colon S \to S'$ be a surjective semiring homomorphism
and let $\mathcal C$ be a class of $S$-graphs. Then $(\mathcal C, h)$
satisfies the strong closure condition if, and only if, the following two
conditions hold:
- (a) the weak closure condition is satisfied for $(\mathcal C, h)$;
- (b) for every $H \in h(\mathcal C)$, $h^{-1}(H) \subseteq \mathcal C$, that
  is, every $S$-graph $G$ with $h(G) = H$ lies in $\mathcal C$.

Moreover, (a) does not imply (b): there exist lattice semirings
$\mathcal L, \mathcal L'$, a surjective homomorphism
$h \colon \mathcal L \to \mathcal L'$ and a class $\mathcal C$ of
$\mathcal L$-graphs that is recognised by a query algorithm such that
$(\mathcal C, h)$ satisfies the weak closure condition but not the strong
one.

# Formalization notes

In the second part, the lattice semirings are `LatticeSemiring L` and
`LatticeSemiring L'` for nontrivial bounded distributive lattices `L`,
`L'`, and "a class recognised by a query algorithm `A`" is `A.Class`.
-/

namespace Lax190964.StrongClosureCharacterisation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Strong closure is weak closure together with closure under
`h`-preimages of graphs in `h(𝒞)`. -/
axiom strongClosure_iff {S S' : Type} [CommSemiring S] [Nontrivial S]
    [CommSemiring S'] [Nontrivial S'] (h : S →+* S') (hs : Function.Surjective h)
    (C : Set (SGraph S)) :
    StrongClosure h C ↔
      WeakClosure h C ∧ ∀ H ∈ image h C, ∀ G : SGraph S, G.map h = H → G ∈ C

/-- The weak closure condition does not imply the strong one, already for
lattice semirings and classes recognised by query algorithms. -/
axiom exists_weakClosure_not_strongClosure :
    ∃ (L L' : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (_ : Nontrivial L)
      (_ : DistribLattice L') (_ : BoundedOrder L') (_ : Nontrivial L')
      (h : LatticeSemiring L →+* LatticeSemiring L')
      (A : QueryAlgorithm (LatticeSemiring L)),
      Function.Surjective h ∧ WeakClosure h A.Class ∧ ¬ StrongClosure h A.Class

end Lax190964.StrongClosureCharacterisation
