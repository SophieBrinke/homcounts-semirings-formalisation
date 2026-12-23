import Mathlib.Order.PrimeIdeal

/-!
---
title: Prime ideal theorem for distributive lattices
type: lemma
---
**Lemma 6.9** (Prime Ideal Theorem, see Davey and Priestley, Theorem
10.21). Let $\mathcal L$ be a lattice semiring. A *prime ideal* is a
non-empty proper subset $P \subsetneq L$ that is downward closed, closed
under $\sqcup$, and satisfies $\ell_1 \in P$ or $\ell_2 \in P$ whenever
$\ell_1 \sqcap \ell_2 \in P$. For all $\ell_1, \ell_2 \in L$ with
$\ell_1 \not\leq \ell_2$ there is a prime ideal $P$ such that
$\ell_1 \notin P$ and $\ell_2 \in P$.

# Formalization notes

The statement is about the underlying bounded distributive lattice `L`.
Prime ideals are Mathlib's `Order.Ideal.IsPrime`: an `Order.Ideal` is a
non-empty, downward closed, upward directed set (for lattices: closed under
`⊔`), `IsPrime` asks it to be proper with a complement that is a filter,
which for lattices is the condition on `⊓` above.
-/

namespace Lax190964.PrimeIdealTheorem

/-- If `a ≰ b`, some prime ideal contains `b` but not `a`. -/
axiom exists_prime_ideal {L : Type} [DistribLattice L] [BoundedOrder L] {a b : L}
    (hab : ¬ a ≤ b) : ∃ P : Order.Ideal L, P.IsPrime ∧ a ∉ P ∧ b ∈ P

end Lax190964.PrimeIdealTheorem
