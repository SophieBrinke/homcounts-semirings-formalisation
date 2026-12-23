import Lax382186.SemiringProperties
import Lax382186.Embeddings

/-!
---
title: Characterisations by embeddings
type: proposition
---
Let $S$ be a commutative semiring.
1. $S$ is cancellative if, and only if, it embeds into a ring.
2. $S$ is cancellative and torsion-free if, and only if, it embeds into a
   $\mathbb Q$-algebra.
3. $S$ has the multiset power sum property if, and only if, it embeds into a
   field of characteristic $0$.

This is Proposition 3.7.
-/

namespace Lax382186.EmbeddingCharacterisations

open Lax382186.SemiringProperties Lax382186.Embeddings

variable (S : Type) [CommSemiring S] [Nontrivial S]

/-- Item 1. -/
axiom cancellative_iff : Cancellative S ↔ EmbedsIntoRing S

/-- Item 2. -/
axiom cancellative_torsionFree_iff :
    Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S

/-- Item 3. -/
axiom powerSumProperty_iff :
    MultisetPowerSumProperty S ↔ EmbedsIntoCharZeroField S

end Lax382186.EmbeddingCharacterisations
