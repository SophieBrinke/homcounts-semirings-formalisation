import Lax382186.HomomorphismCounts
import Lax382186.ConstructionTrees
import Lax382186.SemiringProperties
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fin.Tuple.Basic

/-!
---
title: Products over a vertex are linear combinations of homomorphism counts
type: lemma
---
Let $S$ be a cancellative, torsion-free commutative semiring and
$\iota \colon S \to A$ an embedding into a commutative $\mathbb Q$-algebra.
Fix $\ell, k, q, n \in \mathbb N$. Let $F_1, \dots, F_m \in \mathcal T^k_q$
be pattern graphs with labels $a_1, \dots, a_{\ell+1}$, and let
$\alpha_1, \dots, \alpha_m \in \mathbb Q$. There are pattern graphs
$F'_1, \dots, F'_{m'} \in \mathcal T^k_{q+1}$ with labels
$a_1, \dots, a_\ell$ and coefficients
$\alpha'_1, \dots, \alpha'_{m'} \in \mathbb Q$ such that for every $S$-graph
$G$ with $n$ vertices and every $\bar b \in V(G)^\ell$
$$\prod_{b_{\ell+1} \in V(G)} \Big( \sum_{i=1}^m \alpha_i \cdot \iota(\hom_S(F_i[\bar a a_{\ell+1}], G[\bar b b_{\ell+1}])) \Big)
  = \sum_{j=1}^{m'} \alpha'_j \cdot \iota(\hom_S(F'_j[\bar a], G[\bar b])).$$
This is Lemma 4.6, stated for an arbitrary embedding into a commutative
$\mathbb Q$-algebra.

# Formalization notes

The labels $a_1, \dots, a_{\ell+1}$ are `Fin (ℓ + 1)`, the last one being
$a_{\ell+1}$, and `Fin.snoc b v` is the tuple $\bar b\, v$. Membership of a
labelled pattern graph in $\mathcal T^k_q$ is `Constructible k q`.
-/

namespace Lax382186.UniversalQuantifierProducts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.ConstructionTrees Lax382186.SemiringProperties

/-- A product over the last label of a `ℚ`-linear combination of labelled
homomorphism counts is again such a linear combination, for graphs of a
fixed size `n`. -/
axiom exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S)
    {A : Type} [CommRing A] [Algebra ℚ A] (ι : S →+* A) (hι : Function.Injective ι)
    (ℓ k q n m : ℕ) (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (α : Fin m → ℚ)
    (hF : ∀ i, Constructible k q (F i)) :
    ∃ (m' : ℕ) (F' : Fin m' → LabelledPattern (Fin ℓ)) (α' : Fin m' → ℚ),
      (∀ j, Constructible k (q + 1) (F' j)) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∀ b : Fin ℓ → G.V,
        ∏ᶠ v : G.V, ∑ i, α i • ι (homLabelled (F i) G (Fin.snoc (α := fun _ => G.V) b v)) =
          ∑ j, α' j • ι (homLabelled (F' j) G b)

end Lax382186.UniversalQuantifierProducts
