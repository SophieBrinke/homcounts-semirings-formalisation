import Lax382186.ConstructionTrees

/-!
---
title: Constructible pattern graphs have bounded treewidth and treedepth
type: theorem
---
Every pattern graph in $\mathcal T^k_q$, that is, every
$(k,q)$-constructible pattern graph, has treewidth at most $k - 1$ and
treedepth at most $q$. This is the fact about $\mathcal T^k_q$ quoted from
Adler, Fluck, Seppelt and Spitzer in Section 2.3.
-/

namespace Lax382186.ConstructibleWidthDepth

open Lax382186.Patterns Lax382186.ConstructionTrees

/-- `F ∈ T^k_q` implies `tw(F) ≤ k - 1` and `td(F) ≤ q`. -/
axiom tw_le_and_td_le (k q : ℕ) (F : Pattern) (h : InT k q F) :
    F.tw ≤ k - 1 ∧ F.td ≤ q

end Lax382186.ConstructibleWidthDepth
