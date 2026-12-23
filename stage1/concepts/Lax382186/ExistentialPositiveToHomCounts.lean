import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.ConstructionTrees

/-!
---
title: Existential positive sentences are linear combinations of homomorphism counts
type: lemma
---
Let $S$ be a commutative semiring, $k, q \in \mathbb N$ and $\varphi$ an
existential positive sentence with at most $k$ variables and of quantifier
rank at most $q$. There are finitely many pattern graphs
$F_1, \dots, F_m \in \mathcal T^k_q$ and coefficients
$\alpha_1, \dots, \alpha_m \in \mathbb N$ such that for every $S$-graph $G$
$$\sum_{i=1}^m \alpha_i * \hom_S(F_i, G) = \pi_G[\![\varphi]\!].$$
This is Lemma 4.4.
-/

namespace Lax382186.ExistentialPositiveToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees

/-- An existential positive sentence of `FO^k_q` is an `ℕ`-linear combination
of homomorphism counts from pattern graphs in `T^k_q`. -/
axiom exists_linear_combination {S : Type} [CommSemiring S] (k q : ℕ) (φ : Formula)
    (hφ : φ.IsExistentialPositive) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k)
    (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℕ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, ∑ i, α i • hom (F i) G = φ.value G

end Lax382186.ExistentialPositiveToHomCounts
