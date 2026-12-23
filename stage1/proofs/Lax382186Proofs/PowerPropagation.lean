import Lax382186.PowerPropagation
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

namespace Lax382186Proofs.PowerPropagation

open Finset

variable {S : Type} [CommSemiring S]

/-- Exponents can be shifted from `s` to `t` under `n • _`. -/
theorem nsmul_shift (s t : S) (n : ℕ) (h : n • s = n • t) (a b : ℕ) :
    n • (s ^ a * t ^ b) = n • t ^ (a + b) := by
  rw [nsmul_eq_mul, nsmul_eq_mul] at h ⊢
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    calc (n : S) * (s ^ (a + 1) * t ^ b) = s ^ a * t ^ b * ((n : S) * s) := by ring
      _ = s ^ a * t ^ b * ((n : S) * t) := by rw [h]
      _ = (n : S) * (s ^ a * t ^ (b + 1)) := by ring
      _ = (n : S) * t ^ (a + 1 + b) := by rw [ih]; ring_nf

/--
---
conclusion: Lax382186.PowerPropagation.nsmul_pow_eq
---
Shift the exponent from `s` to `t` one factor at a time.
-/
theorem nsmul_pow_eq (s t : S) (n k : ℕ) (h : n • s = n • t) :
    n • s ^ k = n • t ^ k := by
  simpa using nsmul_shift s t n h k 0

/-- If `A + xᵢ = A + yᵢ` for all `i`, then `A + ∑ xᵢ = A + ∑ yᵢ`. -/
theorem add_sum_eq {ι : Type} (A : S) (x y : ι → S) (s : Finset ι)
    (h : ∀ i ∈ s, A + x i = A + y i) : A + ∑ i ∈ s, x i = A + ∑ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    have ih' := ih fun i hi => h i (mem_insert_of_mem hi)
    calc A + (x j + ∑ i ∈ s, x i) = (A + x j) + ∑ i ∈ s, x i := by ring
      _ = (A + y j) + ∑ i ∈ s, x i := by rw [h j (mem_insert_self j s)]
      _ = y j + (A + ∑ i ∈ s, x i) := by ring
      _ = y j + (A + ∑ i ∈ s, y i) := by rw [ih']
      _ = A + (y j + ∑ i ∈ s, y i) := by ring

/--
---
conclusion: Lax382186.PowerPropagation.pow_add_pow_eq
---
Strong induction on `k`. With `w = s + u = t + u`, the geometric sum identity
gives `w^(m+1) = t^(m+1) + u ∑_{i ≤ m} w^i t^(m-i)` and the same with `s`;
the summands agree after adding `u w^m` by the induction hypothesis, and the
summand `i = m` supplies that term.
-/
theorem pow_add_pow_eq (s t u : S) (k : ℕ) (h : s + u = t + u) :
    s ^ k + (t + u) ^ k = t ^ k + (t + u) ^ k := by
  set w := t + u with hw
  have hs : u + s = w := by rw [add_comm, h]
  have ht : u + t = w := by rw [add_comm]
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases k with _ | m
  · simp
  have gs := geom_sum₂_mul_add u s (m + 1)
  have gt := geom_sum₂_mul_add u t (m + 1)
  rw [hs] at gs; rw [ht] at gt
  simp only [Nat.add_sub_cancel, sum_range_succ, Nat.sub_self, pow_zero, mul_one] at gs gt
  -- the common term `u * w^m`
  set A := u * w ^ m
  have key : A + ∑ i ∈ range m, u * (w ^ i * t ^ (m - i)) =
      A + ∑ i ∈ range m, u * (w ^ i * s ^ (m - i)) := by
    apply add_sum_eq
    intro i hi
    have hi' : i < m := mem_range.mp hi
    have := ih (m - i) (by omega)
    have hm : w ^ m = w ^ i * w ^ (m - i) := by rw [← pow_add]; congr 1; omega
    calc A + u * (w ^ i * t ^ (m - i)) = u * w ^ i * (t ^ (m - i) + w ^ (m - i)) := by
          rw [show A = u * w ^ m from rfl, hm]; ring
      _ = u * w ^ i * (s ^ (m - i) + w ^ (m - i)) := by rw [this]
      _ = A + u * (w ^ i * s ^ (m - i)) := by
          rw [show A = u * w ^ m from rfl, hm]; ring
  have et : (∑ x ∈ range m, w ^ x * t ^ (m - x) + w ^ m) * u =
      A + ∑ i ∈ range m, u * (w ^ i * t ^ (m - i)) := by
    rw [add_mul, sum_mul, add_comm]
    exact congrArg₂ (· + ·) (by simp only [A]; ring) (sum_congr rfl fun i _ => by ring)
  have es : (∑ x ∈ range m, w ^ x * s ^ (m - x) + w ^ m) * u =
      A + ∑ i ∈ range m, u * (w ^ i * s ^ (m - i)) := by
    rw [add_mul, sum_mul, add_comm]
    exact congrArg₂ (· + ·) (by simp only [A]; ring) (sum_congr rfl fun i _ => by ring)
  rw [et] at gt; rw [es] at gs
  calc s ^ (m + 1) + w ^ (m + 1)
      = s ^ (m + 1) + t ^ (m + 1) + (A + ∑ i ∈ range m, u * (w ^ i * t ^ (m - i))) := by
        rw [← gt]; ring
    _ = s ^ (m + 1) + t ^ (m + 1) + (A + ∑ i ∈ range m, u * (w ^ i * s ^ (m - i))) := by
        rw [key]
    _ = t ^ (m + 1) + w ^ (m + 1) := by
        rw [← gs]; ring

end Lax382186Proofs.PowerPropagation
