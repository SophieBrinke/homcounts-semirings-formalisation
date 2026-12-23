import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.ConstructionTrees
import Lax382186.SemiringProperties
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Rat

/-!
---
title: First-order sentences are rational combinations of homomorphism counts
type: lemma
---
Let $S$ be a cancellative, torsion-free commutative semiring and
$\iota \colon S \to A$ an embedding into a commutative $\mathbb Q$-algebra.
Fix $k, q, n \in \mathbb N$ and let $\varphi$ be a sentence of
$\mathrm{FO}$ with at most $k$ variables and of quantifier rank at most $q$.
There are finitely many pattern graphs
$F_1, \dots, F_m \in \mathcal T^k_q$ and coefficients
$\alpha_1, \dots, \alpha_m \in \mathbb Q$ such that for every $S$-graph $G$
with $n$ vertices
$$\sum_{i=1}^m \alpha_i \cdot \iota(\hom_S(F_i, G)) = \iota(\pi_G[\![\varphi]\!]).$$
This is Lemma 4.7, stated for an arbitrary embedding into a commutative
$\mathbb Q$-algebra.
-/

namespace Lax382186.FullLogicToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees Lax382186.SemiringProperties

/-- On `S`-graphs with `n` vertices, a sentence of `FO^k_q` is, after
embedding into a `ℚ`-algebra, a `ℚ`-linear combination of homomorphism
counts from pattern graphs in `T^k_q`. -/
axiom exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S)
    {A : Type} [CommRing A] [Algebra ℚ A] (ι : S →+* A) (hι : Function.Injective ι)
    (k q n : ℕ) (φ : Formula) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℚ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∑ i, α i • ι (hom (F i) G) = ι (φ.value G)

end Lax382186.FullLogicToHomCounts
