import Lax190964.LatticeSemirings
import Lax190964.QueryAlgorithms
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
---
title: Preservation fails for a non-lattice target semiring
type: proposition
---
**Proposition 6.17.** Let $h \colon \mathbb Z[x] \to \mathbb Z[i]$ be the ring
homomorphism that maps $x$ to $i$, i.e. $h(\sum a_j x^j) = \sum a_j i^j$.
There exists a reduced query algorithm $(\mathcal F, X)$ that recognises a
class $\mathcal C$ of $\mathbb Z[x]$-graphs such that $(\mathcal C, h)$
satisfies the strong closure condition but $(\mathcal F, h(X))$ does not
recognise $h(\mathcal C)$.

# Formalization notes

$\mathbb Z[x]$ is `Polynomial ℤ` and $\mathbb Z[i]$ is Mathlib's ring of
Gaussian integers `GaussianInt` ($= \mathbb Z[\sqrt{-1}]$), with
$i = \sqrt{-1}$ = `Zsqrtd.sqrtd`. $h$ is evaluation at $i$. "$(\mathcal F,
h(X))$ does not recognise $h(\mathcal C)$" is "$h$ does not preserve the
algorithm".
-/

namespace Lax190964.StrongSemiringCounterexample

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- Evaluation `ℤ[x] → ℤ[i]`, `x ↦ i`. -/
noncomputable def evalI : Polynomial ℤ →+* GaussianInt :=
  (Polynomial.aeval (Zsqrtd.sqrtd : GaussianInt)).toRingHom

/-- Some strongly closed `ℤ[x]`-class has a reduced query algorithm that
evaluation at `i` does not preserve. -/
axiom exists_not_preserved :
    ∃ (C : Set (SGraph (Polynomial ℤ))) (A : QueryAlgorithm (Polynomial ℤ)),
      A.Reduced ∧ A.Recognises C ∧ StrongClosure evalI C ∧ ¬ A.Preserves evalI

end Lax190964.StrongSemiringCounterexample
