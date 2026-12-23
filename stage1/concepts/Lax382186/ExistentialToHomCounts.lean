import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.ConstructionTrees
import Lax382186.SemiringProperties

/-!
---
title: Existential sentences are integer combinations of homomorphism counts
type: lemma
---
Let $S$ be a cancellative commutative semiring and
$\iota \colon S \to R$ an embedding into a commutative ring. Let
$k, q \in \mathbb N$ and $\varphi$ an existential sentence (possibly with
disequality atoms) with at most $k$ variables and of quantifier rank at most
$q$. There are finitely many pattern graphs
$F_1, \dots, F_m \in \mathcal T^k_q$ and coefficients
$\alpha_1, \dots, \alpha_m \in \mathbb Z$ such that for every $S$-graph $G$
$$\sum_{i=1}^m \alpha_i * \iota(\hom_S(F_i, G)) = \iota(\pi_G[\![\varphi]\!]).$$
This is Lemma 4.5, stated for an arbitrary embedding into a ring (the paper
uses the embedding into the Grothendieck ring of $S$).
-/

namespace Lax382186.ExistentialToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees Lax382186.SemiringProperties

/-- An existential sentence of `FO^k_q` is, after embedding into a ring, a
`ℤ`-linear combination of homomorphism counts from pattern graphs in
`T^k_q`. -/
axiom exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (hS : Cancellative S) {R : Type} [CommRing R] (ι : S →+* R)
    (hι : Function.Injective ι) (k q : ℕ) (φ : Formula)
    (hφ : φ.IsExistential) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℤ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, ∑ i, α i • ι (hom (F i) G) = ι (φ.value G)

end Lax382186.ExistentialToHomCounts
