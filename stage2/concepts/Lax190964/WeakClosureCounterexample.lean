import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms
import Mathlib.Algebra.MvPolynomial.Basic

/-!
---
title: The weak closure condition does not suffice in general
type: proposition
---
**Proposition 6.16.** Let $Y = \{Y_i \mid i \in \mathbb N\}$ be a countably
infinite set of variables, and let $h \colon \mathbb N[Y] \to \mathbb B$ be
the semiring homomorphism with $\ker(h) = \{0\}$. There exists an
$\mathbb N[Y]$-class $\mathcal C$ such that $(\mathcal C, h)$ satisfies the
weak closure condition but there is a reduced query algorithm for
$\mathcal C$ which is not preserved by $h$.

# Formalization notes

$\mathbb N[Y]$ is `MvPolynomial ℕ ℕ`, the polynomials with natural
coefficients in the variables $Y_i$, $i \in \mathbb N$. The statement is
made for every semiring homomorphism `h` with `h p = 0 → p = 0` (there is
exactly one, $p \mapsto [p \neq 0]$).
-/

namespace Lax190964.WeakClosureCounterexample

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- For `h : ℕ[Y] → 𝔹` with trivial kernel, some weakly closed class has a
reduced query algorithm that `h` does not preserve. -/
axiom exists_not_preserved (h : MvPolynomial ℕ ℕ →+* Boolean)
    (hker : ∀ p, h p = 0 → p = 0) :
    ∃ (C : Set (SGraph (MvPolynomial ℕ ℕ))) (A : QueryAlgorithm (MvPolynomial ℕ ℕ)),
      WeakClosure h C ∧ A.Reduced ∧ A.Recognises C ∧ ¬ A.Preserves h

end Lax190964.WeakClosureCounterexample
