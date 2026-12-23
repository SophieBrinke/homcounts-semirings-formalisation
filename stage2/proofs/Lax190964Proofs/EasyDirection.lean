import Lax190964.EasyDirection
import Lax382186.HomCountsCommute

namespace Lax190964Proofs.EasyDirection

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/--
---
conclusion: Lax190964.EasyDirection.image_subset
---
If `G ∈ 𝒞` has counts `t ∈ X`, then by Prop. 2.5 (`hom_map`) the counts of
`h(G)` are `h ∘ t ∈ h(X)`, so `h(G)` is accepted by `(𝓕, h(X))`.
-/
theorem image_subset {S S' : Type} [CommSemiring S] [Nontrivial S] [CommSemiring S']
    [Nontrivial S'] (h : S →+* S') (A : QueryAlgorithm S) :
    image h A.Class ⊆ (A.map h).Class := by
  rintro _ ⟨G, hG, rfl⟩
  exact ⟨A.counts G, hG, funext fun i =>
    (Lax382186.HomCountsCommute.hom_map h G (A.F i)).symm⟩

end Lax190964Proofs.EasyDirection
