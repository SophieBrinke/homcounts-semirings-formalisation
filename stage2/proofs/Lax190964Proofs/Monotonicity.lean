import Lax190964.Monotonicity
import Lax190964.LatticeSemirings
import Lax382186.HomomorphismCounts

/-!
# Lemma 6.13: homomorphism counts into lattice semirings are monotone

In a lattice semiring, finite sums are suprema and multiset products are
infima. Hence `hom F G` is the supremum over all maps `φ : V(F) → V(G)` of
the infimum of the edge annotations, and raising annotations along a
bijection raises every term.
-/

namespace Lax190964Proofs.Monotonicity

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings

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
conclusion: Lax190964.Monotonicity.hom_le
---
`hom F G` is the supremum over maps `φ` of the infimum of the edge annotations
`π_G(φ u, φ v)`; each such infimum is below the one for `f ∘ φ` in `H`, since
infima are monotone, and that one is below `hom F H`.
-/
theorem hom_le {L : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    (G H : SGraph (LatticeSemiring L)) (f : G.V ≃ H.V)
    (hf : ∀ u v, G.π u v ≤ H.π (f u) (f v)) (F : Pattern) :
    hom F G ≤ hom F H := by
  unfold hom
  refine finsum_le _ _ fun φ => le_trans ?_ (le_finsum _ (f ∘ φ))
  unfold mapValue
  rw [multiset_prod_eq_inf, multiset_prod_eq_inf, Multiset.le_inf]
  intro b hb
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hb
  refine le_trans (Multiset.inf_le (Multiset.mem_map_of_mem _ he)) ?_
  induction e using Sym2.ind with
  | h u v => exact hf (φ u) (φ v)

end Lax190964Proofs.Monotonicity
