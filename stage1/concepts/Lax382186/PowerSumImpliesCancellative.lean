import Lax382186.SemiringProperties

/-!
---
title: The multiset power sum property implies cancellativity and torsion-freeness
type: proposition
---
Every commutative semiring with the multiset power sum property is
cancellative and torsion-free. This is Proposition 3.5.
-/

namespace Lax382186.PowerSumImpliesCancellative

open Lax382186.SemiringProperties

/-- MPSP implies cancellative and torsion-free. -/
axiom cancellative_and_torsionFree {S : Type} [CommSemiring S] [Nontrivial S]
    (h : MultisetPowerSumProperty S) :
    Cancellative S ∧ TorsionFree S

end Lax382186.PowerSumImpliesCancellative
