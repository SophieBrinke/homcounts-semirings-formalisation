import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.SemiringProperties
import Lax382186.Embeddings

/-!
---
title: When do semiring homomorphism counts count?
type: theorem
---
Let $S$ be a commutative semiring. The following hold for equivalence
relations on finite $S$-graphs.
1. For every $k \in \mathbb N$, equivalence in the $(k+1)$-variable fragment
   of existential positive $\mathrm{FO}$ with $S$-semantics coincides with
   $\equiv^S_{\mathrm{tw}\,k}$, and equivalence in the quantifier-rank-$k$
   fragment of existential positive $\mathrm{FO}$ coincides with
   $\equiv^S_{\mathrm{td}\,k}$.
2. Equivalence in full $(k+1)$-variable $\mathrm{FO}$ with $S$-semantics
   coincides with $\equiv^S_{\mathrm{tw}\,k}$ for every $k \in \mathbb N$
   $\iff$ $S$ is cancellative and torsion-free
   $\iff$ $S$ embeds into a $\mathbb Q$-algebra.
3. Equivalence in full quantifier-rank-$k$ $\mathrm{FO}$ with $S$-semantics
   coincides with $\equiv^S_{\mathrm{td}\,k}$ for every $k \in \mathbb N$
   $\iff$ $S$ is cancellative and torsion-free
   $\iff$ $S$ embeds into a $\mathbb Q$-algebra.
4. $\equiv^S$ coincides with isomorphism
   $\iff$ $S$ has the multiset power sum property
   $\iff$ $S$ embeds into a field of characteristic $0$.

This is Theorem 1.1. Here, full $\mathrm{FO}$ is negation-free first-order
logic with equality and disequality atoms.
-/

namespace Lax382186.MainTheorem

open Lax382186.SGraphs Lax382186.HomomorphismCounts Lax382186.FirstOrderLogic
  Lax382186.SemiringProperties Lax382186.Embeddings

variable (S : Type) [CommSemiring S] [Nontrivial S]

/-- Item 1. -/
axiom existentialPositive :
    (∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive ∧ φ.vars.card ≤ k + 1) G H ↔
        HomEquivTw S k G H) ∧
    (∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive ∧ φ.qr ≤ k) G H ↔
        HomEquivTd S k G H)

/-- Item 2. -/
axiom variables_treewidth :
    ((∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.vars.card ≤ k + 1) G H ↔ HomEquivTw S k G H) ↔
        Cancellative S ∧ TorsionFree S) ∧
    (Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S)

/-- Item 3. -/
axiom quantifierRank_treedepth :
    ((∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.qr ≤ k) G H ↔ HomEquivTd S k G H) ↔
        Cancellative S ∧ TorsionFree S) ∧
    (Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S)

/-- Item 4. -/
axiom isomorphism :
    ((∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) ↔ MultisetPowerSumProperty S) ∧
    (MultisetPowerSumProperty S ↔ EmbedsIntoCharZeroField S)

end Lax382186.MainTheorem
