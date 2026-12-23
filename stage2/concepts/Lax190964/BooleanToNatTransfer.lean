import Lax190964.LatticeSemirings
import Lax382186.HomomorphismCounts
import Mathlib.Data.Nat.Cast.Basic

/-!
---
title: Equal Boolean counts can be made equal natural counts
type: lemma
---
**Lemma 6.8** (ten Cate, Dalmau, Kolaitis and Wu, proof of Theorem 5.2).
Let $\mathcal F = (F_1, \dots, F_k)$ be a tuple of connected pattern graphs,
and $G, H$ Boolean graphs such that $\hom_{\mathbb B}(\mathcal F, G) =
\hom_{\mathbb B}(\mathcal F, H)$. Then there are Boolean graphs $G', H'$
such that $G' \equiv^{\mathbb B} G$, $H' \equiv^{\mathbb B} H$, and
$\hom_{\mathbb N}(\mathcal F, G') = \hom_{\mathbb N}(\mathcal F, H')$, where in
the last equation $G'$ and $H'$ are read as $\mathbb N$-graphs with
annotations in $\{0, 1\}$.

# Formalization notes

A Boolean graph is an `SGraph Boolean`. The graphs $G', H'$ are given as
$\mathbb N$-graphs with all annotations in $\{0, 1\}$; the Boolean graph they
stand for is their image under the unique semiring homomorphism
$\mathbb N \to \mathbb B$ (`Nat.castRingHom Boolean`, sending $0$ to $0$
and every $n > 0$ to $1$), which is a bijection between $\{0,1\}$ and
$\mathbb B$.
-/

namespace Lax190964.BooleanToNatTransfer

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings

/-- Boolean graphs with equal `𝓕`-counts are homomorphically equivalent to
`{0,1}`-graphs with equal natural `𝓕`-counts. -/
axiom exists_nat_graphs {k : ℕ} (F : Fin k → Pattern) (hF : ∀ i, (F i).Connected)
    (G H : SGraph Boolean) (hGH : ∀ i, hom (F i) G = hom (F i) H) :
    ∃ G' H' : SGraph ℕ, (∀ u v, G'.π u v ≤ 1) ∧ (∀ u v, H'.π u v ≤ 1) ∧
      HomEquiv Boolean (G'.map (Nat.castRingHom Boolean)) G ∧
      HomEquiv Boolean (H'.map (Nat.castRingHom Boolean)) H ∧
      ∀ i, hom (F i) G' = hom (F i) H'

end Lax190964.BooleanToNatTransfer
