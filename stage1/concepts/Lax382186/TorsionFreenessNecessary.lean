import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.SemiringProperties

/-!
---
title: Torsion-freeness is necessary
type: theorem
---
Let $S$ be a commutative semiring. If the relations
$\equiv^S_{\mathrm{tw}\,1}$ and $\equiv^S_{\mathrm{FO}^2}$ coincide on all
$S$-graphs, or if $\equiv^S_{\mathrm{td}\,2}$ and $\equiv^S_{\mathrm{FO}_2}$
coincide on all $S$-graphs, then $S$ is torsion-free. This is Theorem 4.8.
-/

namespace Lax382186.TorsionFreenessNecessary

open Lax382186.SGraphs Lax382186.HomomorphismCounts Lax382186.FirstOrderLogic
  Lax382186.SemiringProperties

/-- If `≡_{tw 1} = ≡_{FO^2}` or `≡_{td 2} = ≡_{FO_2}`, then `S` is
torsion-free. -/
axiom torsionFree {S : Type} [CommSemiring S] [Nontrivial S]
    (h : (∀ G H : SGraph S,
          HomEquivTw S 1 G H ↔ LogicallyEquivalent S (fun φ => φ.vars.card ≤ 2) G H) ∨
        (∀ G H : SGraph S,
          HomEquivTd S 2 G H ↔ LogicallyEquivalent S (fun φ => φ.qr ≤ 2) G H)) :
    TorsionFree S

end Lax382186.TorsionFreenessNecessary
