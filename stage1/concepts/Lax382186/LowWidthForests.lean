import Lax382186.Patterns
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
---
title: Pattern graphs of treewidth at most 1 or treedepth at most 2 are forests
type: lemma
---
Let $F$ be a pattern graph with $\mathrm{tw}(F) \leq 1$ or
$\mathrm{td}(F) \leq 2$. Then the underlying simple graph of $F$, without
loops and multiple edges, is a forest. This is Lemma 2.8; for treedepth it
rests on the fact that graphs of treedepth at most $2$ are disjoint unions
of stars (Nešetřil and Ossona de Mendez).
-/

namespace Lax382186.LowWidthForests

open Lax382186.Patterns

/-- Treewidth at most `1` or treedepth at most `2` makes the underlying
simple graph acyclic. -/
axiom isAcyclic_of_tw_le_one_or_td_le_two (F : Pattern) (h : F.tw ≤ 1 ∨ F.td ≤ 2) :
    F.underlying.IsAcyclic

end Lax382186.LowWidthForests
