import Lax190964.PrimeIdealTheorem
import Mathlib.Order.PrimeSeparator

namespace Lax190964Proofs.PrimeIdealTheorem

/--
---
conclusion: Lax190964.PrimeIdealTheorem.exists_prime_ideal
---
The principal filter of `a` and the principal ideal of `b` are disjoint since `a ≰ b`;
Mathlib's prime separator theorem (Zorn) yields a prime ideal containing the principal
ideal of `b` and disjoint from the principal filter of `a`.
-/
theorem exists_prime_ideal {L : Type} [DistribLattice L] [BoundedOrder L] {a b : L}
    (hab : ¬ a ≤ b) : ∃ P : Order.Ideal L, P.IsPrime ∧ a ∉ P ∧ b ∈ P := by
  have hdisj : Disjoint ((Order.PFilter.principal a : Order.PFilter L) : Set L)
      ((Order.Ideal.principal b : Order.Ideal L) : Set L) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    exact hab (le_trans (Order.PFilter.mem_principal.1 hx) (Order.Ideal.mem_principal.1 hx'))
  obtain ⟨J, hJ, hIJ, hFJ⟩ := DistribLattice.prime_ideal_of_disjoint_filter_ideal hdisj
  refine ⟨J, hJ, ?_, hIJ Order.Ideal.mem_principal_self⟩
  intro haJ
  exact Set.disjoint_left.1 hFJ (Order.PFilter.mem_principal.2 le_rfl) haJ

end Lax190964Proofs.PrimeIdealTheorem
