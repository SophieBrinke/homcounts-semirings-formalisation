import Lax382186.SemiringProperties

/-!
---
title: Cancellativity and torsion-freeness do not imply the multiset power sum property
type: proposition
---
There is a commutative semiring (with $0 \neq 1$) that is cancellative and
torsion-free but does not have the multiset power sum property. The paper's
example is the semiring of multilinear polynomials in $\mathbb N[x,y]$
(Proposition 3.6).
-/

namespace Lax382186.TrioCounterexample

open Lax382186.SemiringProperties

/-- Some semiring is cancellative and torsion-free without the multiset
power sum property. -/
axiom exists_not_powerSumProperty :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      Cancellative S ∧ TorsionFree S ∧ ¬ MultisetPowerSumProperty S

end Lax382186.TrioCounterexample
