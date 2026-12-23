import Lax382186.PropertyIndependence
import Mathlib.Data.ENat.Basic
import Mathlib.Data.ZMod.Basic

/-!
Proof of Proposition 3.3: cancellativity and torsion-freeness are independent.
We use simpler witnesses than the paper: `ℕ∞` (torsion-free, not cancellative)
and `ZMod 2` (cancellative, not torsion-free).
-/

namespace Lax382186Proofs.PropertyIndependence

open Lax382186.SemiringProperties

/-- `ℕ∞` is torsion-free: `n • a = n • b` with `n > 0` forces `a = b`. -/
theorem enat_torsionFree : TorsionFree ℕ∞ := by
  intro n a b hn h
  simp only [nsmul_eq_mul] at h
  have hn' : (n : ℕ∞) ≠ 0 := by exact_mod_cast hn.ne'
  induction a using ENat.recTopCoe <;> induction b using ENat.recTopCoe
  · rfl
  · rename_i m
    rw [ENat.mul_top hn'] at h
    exact absurd h.symm (by exact_mod_cast ENat.natCast_ne_top (n * m))
  · rename_i m
    rw [ENat.mul_top hn'] at h
    exact absurd h (by exact_mod_cast ENat.natCast_ne_top (n * m))
  · rename_i m k
    have : n * m = n * k := by exact_mod_cast h
    rw [Nat.eq_of_mul_eq_mul_left hn this]

/-- `ℕ∞` is not cancellative: `0 + ⊤ = 1 + ⊤`. -/
theorem enat_not_cancellative : ¬ Cancellative ℕ∞ := by
  intro h
  have := h 0 1 ⊤ (by simp)
  exact zero_ne_one this

/--
---
conclusion: Lax382186.PropertyIndependence.exists_torsionFree_not_cancellative
---
The witness is the semiring `ℕ∞ = ℕ ∪ {∞}` of extended naturals: multiplication
by a positive `n` is injective, but `0 + ∞ = 1 + ∞`.
-/
theorem exists_torsionFree_not_cancellative :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      TorsionFree S ∧ ¬ Cancellative S :=
  ⟨ℕ∞, inferInstance, inferInstance, enat_torsionFree, enat_not_cancellative⟩

/--
---
conclusion: Lax382186.PropertyIndependence.exists_cancellative_not_torsionFree
---
The witness is the field `ZMod 2`: it is a ring, hence cancellative, but
`2 • 1 = 0 = 2 • 0` while `1 ≠ 0`.
-/
theorem exists_cancellative_not_torsionFree :
    ∃ (S : Type) (_ : CommSemiring S) (_ : Nontrivial S),
      Cancellative S ∧ ¬ TorsionFree S := by
  refine ⟨ZMod 2, inferInstance, inferInstance, fun a b c h => add_right_cancel h, ?_⟩
  intro h
  exact one_ne_zero (h 2 1 0 (by decide) (by decide))

end Lax382186Proofs.PropertyIndependence
