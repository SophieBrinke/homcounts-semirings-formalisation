import Lax382186.HomCountsCommute
import Mathlib.Algebra.BigOperators.Finprod

namespace Lax382186Proofs

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

/--
---
conclusion: Lax382186.HomCountsCommute.hom_map
---
A semiring homomorphism commutes with the finite sum over maps and the
product over the edge multiset.
-/
theorem hom_map {S S' : Type} [CommSemiring S] [CommSemiring S'] (h : S →+* S')
    (G : SGraph S) (F : Pattern) :
    hom F (G.map h) = h (hom F G) := by
  unfold hom
  rw [map_finsum h (Set.toFinite _)]
  refine finsum_congr fun f => ?_
  unfold mapValue
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => rfl

end Lax382186Proofs
