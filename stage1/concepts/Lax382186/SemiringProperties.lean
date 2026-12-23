import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Ring.Defs

/-!
---
title: Cancellativity, torsion-freeness and the multiset power sum property
type: definition
---
Let $S$ be a commutative semiring. For $n \in \mathbb N$ and $s \in S$,
$n * s = s + \dots + s$ denotes the $n$-fold sum of $s$.

$S$ is *cancellative* if its additive monoid is: $a + c = b + c$ implies
$a = b$ for all $a, b, c \in S$. It is *torsion-free* if its additive monoid
is: $n * a = n * b$ implies $a = b$ for all $a, b \in S$ and all
$n \geq 1$.

A natural number $k$ *distinguishes* two finite multisets $A$ and $B$ of
elements of $S$ if $\sum_{a \in A} a^k \neq \sum_{b \in B} b^k$. The
semiring $S$ has the *multiset power sum property* (MPSP) if any two
distinct finite multisets of elements of $S$ are distinguished by some
$k \geq 0$. Here $0^0 = 1$, so $k = 0$ compares the sizes of the multisets.

# Formalization notes

`n • s` is the $n$-fold sum $n * s$. Sums over a multiset count elements
with multiplicity. In Lean, `0 ^ 0 = 1` holds by definition.
-/

namespace Lax382186.SemiringProperties

variable (S : Type) [CommSemiring S]

/-- The additive monoid of `S` is cancellative. -/
def Cancellative : Prop :=
  ∀ a b c : S, a + c = b + c → a = b

/-- The additive monoid of `S` is torsion-free. -/
def TorsionFree : Prop :=
  ∀ (n : ℕ) (a b : S), 0 < n → n • a = n • b → a = b

/-- The multiset power sum property: any two distinct finite multisets of
elements of `S` differ in the sum of their `k`-th powers for some `k`. -/
def MultisetPowerSumProperty : Prop :=
  ∀ A B : Multiset S, A ≠ B → ∃ k : ℕ, (A.map (· ^ k)).sum ≠ (B.map (· ^ k)).sum

end Lax382186.SemiringProperties
