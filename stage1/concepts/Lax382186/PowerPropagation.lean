import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Group.Nat.Defs

/-!
---
title: Torsion and failures of cancellation propagate to powers
type: lemma
---
Let $S$ be a commutative semiring, $s, t, u \in S$ and $n, k \in \mathbb N$.
1. If $n * s = n * t$, then $n * s^k = n * t^k$.
2. If $s + u = t + u$, then $s^k + (t + u)^k = t^k + (t + u)^k$.

This is Lemma 3.4.
-/

namespace Lax382186.PowerPropagation

variable {S : Type} [CommSemiring S]

/-- Item 1: `n * s = n * t` implies `n * s^k = n * t^k`. -/
axiom nsmul_pow_eq (s t : S) (n k : ℕ) (h : n • s = n • t) :
    n • s ^ k = n • t ^ k

/-- Item 2: `s + u = t + u` implies `s^k + (t + u)^k = t^k + (t + u)^k`. -/
axiom pow_add_pow_eq (s t u : S) (k : ℕ) (h : s + u = t + u) :
    s ^ k + (t + u) ^ k = t ^ k + (t + u) ^ k

end Lax382186.PowerPropagation
