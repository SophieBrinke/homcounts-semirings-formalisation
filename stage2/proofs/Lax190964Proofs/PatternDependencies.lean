import Lax190964.PatternDependencies
import Lax190964.LatticeSemirings
import Lax190964.PatternHomomorphisms
import Lax190964.QueryAlgorithms

/-!
# Lemma 6.14: homomorphisms between patterns bound lattice homomorphism counts

In a lattice semiring, finite sums are suprema and multiset products are
infima. If `g : F → F'` is a homomorphism, then for every map
`f' : V(F') → V(G)` the infimum over the edges of `F` for `f' ∘ g` ranges over
a subset of the annotations seen by `f'` on `F'`, so it is larger; hence
`hom F' G ≤ hom F G`. The statement about reduced query algorithms follows
by realising the tuple as counts of some graph.
-/

namespace Lax190964Proofs.PatternDependencies

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms
  Lax190964.PatternHomomorphisms

variable {L : Type} [DistribLattice L] [BoundedOrder L]

/-- In a lattice semiring, a finite sum is the supremum. -/
theorem finset_sum_eq_sup {ι : Type*} (s : Finset ι) (g : ι → LatticeSemiring L) :
    ∑ i ∈ s, g i = s.sup g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sup_insert, ih]; rfl

/-- In a lattice semiring, the product of a multiset is its infimum. -/
theorem multiset_prod_eq_inf (s : Multiset (LatticeSemiring L)) : s.prod = s.inf := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih => rw [Multiset.prod_cons, Multiset.inf_cons, ih]; rfl

/-- Every summand is below a finite sum. -/
theorem le_finsum {ι : Type*} [Finite ι] (g : ι → LatticeSemiring L) (i : ι) :
    g i ≤ ∑ᶠ j, g j := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finset_sum_eq_sup]
  exact Finset.le_sup (Finset.mem_univ i)

/-- A finite sum is below every common upper bound of its summands. -/
theorem finsum_le {ι : Type*} [Finite ι] (g : ι → LatticeSemiring L) (c : LatticeSemiring L)
    (h : ∀ i, g i ≤ c) : ∑ᶠ i, g i ≤ c := by
  have := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, finset_sum_eq_sup]
  exact Finset.sup_le fun i _ => h i

/--
---
conclusion: Lax190964.PatternDependencies.hom_le_of_mapsInto
---
Sums are suprema and products are infima. For a homomorphism `g : F → F'` and
any `f' : V(F') → V(G)`, every edge of `F` is sent by `f' ∘ g` to an annotation
that `f'` already sees on an edge of `F'`, so the value of `f'` on `F'` is at
most the value of `f' ∘ g` on `F`, which is at most `hom F G`.
-/
theorem hom_le_of_mapsInto {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    {F F' : Pattern} (hFF' : MapsInto F F') (G : SGraph (LatticeSemiring L)) :
    hom F' G ≤ hom F G := by
  obtain ⟨g, hg⟩ := hFF'
  unfold hom
  refine finsum_le _ _ fun f' => le_trans ?_ (le_finsum _ (f' ∘ g))
  unfold mapValue
  rw [multiset_prod_eq_inf, multiset_prod_eq_inf, Multiset.le_inf]
  intro b hb
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hb
  rw [Function.comp_def, ← Function.comp_def f' g, ← Sym2.map_map]
  exact Multiset.inf_le (Multiset.mem_map_of_mem _ (hg e he))

/--
---
conclusion: Lax190964.PatternDependencies.le_of_mapsInto
---
By reducedness, `t` is the tuple of counts of some `L`-graph `G`; then
`t j = hom (F j) G ≤ hom (F i) G = t i` by the first part of the lemma.
-/
theorem le_of_mapsInto {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (A : QueryAlgorithm (LatticeSemiring L)) (hA : A.Reduced) {i j : Fin A.k}
    (hij : MapsInto (A.F i) (A.F j)) {t : Fin A.k → LatticeSemiring L} (ht : t ∈ A.X) :
    t j ≤ t i := by
  obtain ⟨G, rfl⟩ := hA t ht
  exact hom_le_of_mapsInto hij G

end Lax190964Proofs.PatternDependencies
