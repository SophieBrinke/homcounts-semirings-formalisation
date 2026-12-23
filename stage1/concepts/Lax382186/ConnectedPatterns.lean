import Lax382186.HomomorphismCounts

/-!
---
title: Connected pattern graphs suffice
type: lemma
---
Let $G$ and $H$ be $S$-graphs. If $G \not\equiv^S H$, then some *connected*
pattern graph $F$ satisfies $\hom_S(F, G) \neq \hom_S(F, H)$. If
$G \not\equiv^S_{\mathrm{tw}\,k} H$ (resp. $G \not\equiv^S_{\mathrm{td}\,k} H$),
then $F$ can moreover be chosen of treewidth (resp. treedepth) at most $k$.
This is Lemma 2.7.
-/

namespace Lax382186.ConnectedPatterns

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

variable {S : Type} [CommSemiring S]

/-- A connected pattern graph distinguishes any two `S`-graphs that are
distinguished by some pattern graph. -/
axiom exists_connected (G H : SGraph S) (h : ¬ HomEquiv S G H) :
    ∃ F : Pattern, F.Connected ∧ hom F G ≠ hom F H

/-- The same with treewidth at most `k`. -/
axiom exists_connected_tw (k : ℕ) (G H : SGraph S) (h : ¬ HomEquivTw S k G H) :
    ∃ F : Pattern, F.Connected ∧ F.tw ≤ k ∧ hom F G ≠ hom F H

/-- The same with treedepth at most `k`. -/
axiom exists_connected_td (k : ℕ) (G H : SGraph S) (h : ¬ HomEquivTd S k G H) :
    ∃ F : Pattern, F.Connected ∧ F.td ≤ k ∧ hom F G ≠ hom F H

end Lax382186.ConnectedPatterns
