import Lax382186.TrioCounterexample
import Mathlib.Algebra.Group.Prod
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Nat

/-!
Proof of Proposition 3.6 with a simpler witness than the paper's Trio
semiring: the product semiring `ℕ × ℕ`.
-/

namespace Lax382186Proofs.TrioCounterexample

open Lax382186.SemiringProperties

/-- `ℕ × ℕ` is cancellative. -/
theorem prod_cancellative : Cancellative (ℕ × ℕ) :=
  fun _ _ _ h => add_right_cancel h

/-- `ℕ × ℕ` is torsion-free (componentwise). -/
theorem prod_torsionFree : TorsionFree (ℕ × ℕ) := by
  intro n a b hn h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  change n * a.1 = n * b.1 at h1
  change n * a.2 = n * b.2 at h2
  exact Prod.ext (Nat.eq_of_mul_eq_mul_left hn h1) (Nat.eq_of_mul_eq_mul_left hn h2)

/-- The multisets `{(1,0), (0,1)}` and `{(1,1), (0,0)}` have equal power
sums for every `k`. -/
theorem powerSums_eq (k : ℕ) :
    (({((1 : ℕ), (0 : ℕ)), (0, 1)} : Multiset (ℕ × ℕ)).map (· ^ k)).sum =
      (({((1 : ℕ), (1 : ℕ)), (0, 0)} : Multiset (ℕ × ℕ)).map (· ^ k)).sum := by
  rcases k with _ | k <;> simp [Prod.pow_mk]

/-- `ℕ × ℕ` fails the multiset power sum property. -/
theorem prod_not_powerSumProperty : ¬ MultisetPowerSumProperty (ℕ × ℕ) := by
  intro h
  obtain ⟨k, hk⟩ := h {((1 : ℕ), (0 : ℕ)), (0, 1)} {((1 : ℕ), (1 : ℕ)), (0, 0)} (by decide)
  exact hk (powerSums_eq k)

/--
---
conclusion: Lax382186.TrioCounterexample.exists_not_powerSumProperty
---
The witness is the product semiring `ℕ × ℕ` (instead of the paper's Trio
semiring): it is cancellative and torsion-free, but the multisets
`{(1,0), (0,1)}` and `{(1,1), (0,0)}` have the same `k`-th power sum for every `k`,
since `(1,0)` and `(0,1)` are idempotents summing to `(1,1)`.
-/
theorem exists_not_powerSumProperty :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      Cancellative S ∧ TorsionFree S ∧ ¬ MultisetPowerSumProperty S :=
  ⟨ℕ × ℕ, inferInstance, inferInstance, prod_cancellative, prod_torsionFree,
    prod_not_powerSumProperty⟩

end Lax382186Proofs.TrioCounterexample
