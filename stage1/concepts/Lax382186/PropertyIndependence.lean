import Lax382186.SemiringProperties

/-!
---
title: Cancellativity and torsion-freeness are independent
type: proposition
---
There is a commutative semiring (with $0 \neq 1$) that is torsion-free but
not cancellative, and there is one that is cancellative but not
torsion-free. This is Proposition 3.3.
-/

namespace Lax382186.PropertyIndependence

open Lax382186.SemiringProperties

/-- Some semiring is torsion-free but not cancellative. -/
axiom exists_torsionFree_not_cancellative :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      TorsionFree S ∧ ¬ Cancellative S

/-- Some semiring is cancellative but not torsion-free. -/
axiom exists_cancellative_not_torsionFree :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      Cancellative S ∧ ¬ TorsionFree S

end Lax382186.PropertyIndependence
