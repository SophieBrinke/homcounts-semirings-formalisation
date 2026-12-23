import Lax190964.RightInversePreservation
import Lax190964.EasyDirection
import Lax190964.StrongClosureCharacterisation
import Lax382186.HomCountsCommute

namespace Lax190964Proofs.RightInversePreservation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-- `g(h(G)) = (g ∘ h)(G)`. -/
theorem map_map {S S' S'' : Type} [CommSemiring S] [CommSemiring S'] [CommSemiring S'']
    (h : S →+* S') (g : S' →+* S'') (G : SGraph S) :
    (G.map h).map g = G.map (g.comp h) := rfl

/-- `id(G) = G`. -/
theorem map_id {S : Type} [CommSemiring S] (G : SGraph S) :
    G.map (RingHom.id S) = G := by
  cases G; rfl

/-- If `h ∘ g = id`, then `h(g(B)) = B`. -/
theorem map_map_of_comp_eq_id {S S' : Type} [CommSemiring S] [CommSemiring S']
    (h : S →+* S') (g : S' →+* S) (hg : h.comp g = RingHom.id S') (B : SGraph S') :
    (B.map g).map h = B := by
  rw [map_map, hg, map_id]

/-- The `𝓕`-counts of `g(G)` are `g` applied to the `𝓕`-counts of `G`
(Prop. 2.5). Here `G` is an `S'`-graph and `g : S' → S`. -/
theorem counts_map {S S' : Type} [CommSemiring S] [CommSemiring S'] (A : QueryAlgorithm S)
    (g : S' →+* S) (G : SGraph S') :
    A.counts (G.map g) = g ∘ fun i => hom (A.F i) G :=
  funext fun i => Lax382186.HomCountsCommute.hom_map g G (A.F i)

/--
---
conclusion: Lax190964.RightInversePreservation.preserves
---
`h(𝒞) ⊆ 𝒞'` is Lemma 6.6. Conversely, if `B` has counts `h(t)` with `t ∈ X`,
pick `A₀` with counts `t` (reducedness); by Lemma 6.4(b) `g(h(A₀)) ∈ 𝒞`, so
`g(h(t)) ∈ X`, hence `g(B) ∈ 𝒞` and `B = h(g(B)) ∈ h(𝒞)`.
-/
theorem preserves {S S' : Type} [CommSemiring S] [Nontrivial S] [CommSemiring S']
    [Nontrivial S'] (h : S →+* S') (hs : Function.Surjective h) (g : S' →+* S)
    (hg : h.comp g = RingHom.id S') (C : Set (SGraph S)) (hC : StrongClosure h C)
    (A : QueryAlgorithm S) (hA : A.Reduced) (hAC : A.Recognises C) :
    A.Preserves h := by
  have hb := ((Lax190964.StrongClosureCharacterisation.strongClosure_iff h hs C).1 hC).2
  intro B
  constructor
  · intro hB
    exact Lax190964.EasyDirection.image_subset h A hB
  · rintro ⟨t, ht, hBt⟩
    obtain ⟨A₀, hA₀⟩ := hA t ht
    have hA₀C : A₀ ∈ C := (hAC A₀).2 (hA₀ ▸ ht)
    -- `g(h(A₀)) ∈ 𝒞` by Lemma 6.4(b).
    have hghC : (A₀.map h).map g ∈ C :=
      hb (A₀.map h) ⟨A₀, hA₀C, rfl⟩ _ (map_map_of_comp_eq_id h g hg _)
    have hX : g ∘ h ∘ t ∈ A.X := by
      have hcount : A.counts ((A₀.map h).map g) = g ∘ h ∘ t := by
        rw [counts_map, ← hA₀]
        funext i
        exact congrArg g (Lax382186.HomCountsCommute.hom_map h A₀ (A.F i))
      rw [← hcount]
      exact (hAC _).1 hghC
    -- `g(B)` is accepted, hence in `𝒞`, and `h(g(B)) = B`.
    have hgB : B.map g ∈ A.Class := by
      show A.counts (B.map g) ∈ A.X
      have hBt' : (fun i => hom (A.F i) B) = h ∘ t := hBt.symm
      rw [counts_map, hBt']
      exact hX
    exact ⟨B.map g, hgB, map_map_of_comp_eq_id h g hg B⟩

end Lax190964Proofs.RightInversePreservation
