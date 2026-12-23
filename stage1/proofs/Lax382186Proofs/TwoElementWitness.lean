import Lax382186.TwoElementWitness
import Lax382186.EmbeddingCharacterisations
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Set.Finite.Basic

/-! Proof of Lemma D.2: in a cancellative, torsion-free semiring without the
multiset power sum property, the failure is witnessed by two two-element multisets
of non-zero elements. -/

namespace Lax382186Proofs.TwoElementWitness

open Lax382186.SemiringProperties Lax382186.Embeddings

variable {S : Type} [CommSemiring S]

/-- In a cancellative, torsion-free, nontrivial semiring the natural numbers embed. -/
theorem natCast_injective [Nontrivial S] (hc : Cancellative S) (ht : TorsionFree S) :
    Function.Injective (Nat.cast : ℕ → S) := by
  have key : ∀ m k : ℕ, (m : S) = ((m + k : ℕ) : S) → k = 0 := by
    intro m k h
    by_contra hk
    have h1 : (k : S) = 0 := by
      have : (0 : S) + m = (k : S) + m := by
        rw [zero_add, add_comm]; exact h.trans (Nat.cast_add m k)
      exact (hc _ _ _ this).symm
    apply one_ne_zero (α := S)
    exact ht k 1 0 (Nat.pos_of_ne_zero hk) (by rw [nsmul_one, smul_zero, h1])
  intro m n h
  rcases le_total m n with hmn | hmn
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := key m k h; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
    have := key n k h.symm; omega

/-- If `(a + s)(c + s) = 0 = (a + t)(c + t)` for `t < s`, then `a + c + (s + t) = 0`. -/
theorem sum_eq_zero_of_two_roots (ht : TorsionFree S) {a c : S} {s t : ℕ} (hts : t < s)
    (hs : (a + s) * (c + s) = 0) (htt : (a + t) * (c + t) = 0) :
    a + c + ((s + t : ℕ) : S) = 0 := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hts
  have hu : 0 < u + 1 := Nat.succ_pos u
  apply ht (u + 1) _ _ hu
  rw [smul_zero, nsmul_eq_mul]
  have e : (a + ((t + u + 1 : ℕ) : S)) * (c + ((t + u + 1 : ℕ) : S)) =
      (a + t) * (c + t) + ((u + 1 : ℕ) : S) * (a + c + ((t + u + 1 + t : ℕ) : S)) := by
    push_cast; ring
  rw [hs, htt, zero_add] at e
  exact e.symm

/-- `(a + t)(c + t) = 0` holds for only finitely many `t`. -/
theorem finite_roots [Nontrivial S] (hc : Cancellative S) (ht : TorsionFree S) (a c : S) :
    {t : ℕ | (a + t) * (c + t) = 0}.Finite := by
  by_cases h2 : ∃ s t : ℕ, t < s ∧ (a + s) * (c + s) = 0 ∧ (a + t) * (c + t) = 0
  · obtain ⟨s, t, hts, hs, htt⟩ := h2
    have h0 := sum_eq_zero_of_two_roots ht hts hs htt
    refine ((Set.finite_singleton t).insert s).subset ?_
    intro r hr
    simp only [Set.mem_ofPred_eq] at hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases hrs : r = s
    · exact Or.inl hrs
    right
    have h1 : a + c + ((s + r : ℕ) : S) = 0 ∨ a + c + ((r + s : ℕ) : S) = 0 := by
      rcases lt_or_gt_of_ne hrs with h | h
      · exact Or.inl (sum_eq_zero_of_two_roots ht h hs hr)
      · exact Or.inr (sum_eq_zero_of_two_roots ht h hr hs)
    have h1' : a + c + ((s + r : ℕ) : S) = 0 := by
      rcases h1 with h1 | h1
      · exact h1
      · rwa [Nat.add_comm] at h1
    have : ((s + r : ℕ) : S) = ((s + t : ℕ) : S) :=
      hc _ _ (a + c) (by rw [add_comm, h1', add_comm, h0])
    have := natCast_injective hc ht this
    omega
  · push Not at h2
    refine Set.Subsingleton.finite ?_
    intro s hs t htt
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact h2 t s h htt hs
    · exact h2 s t h hs htt

/-- In a ring, `(x + t) * z = 0` with `n • z ≠ 0` for all `n ≥ 1` holds for at most one `t`. -/
theorem finite_roots_linear {R : Type} [CommRing R] (x z : R)
    (hz : ∀ n : ℕ, 0 < n → (n : R) * z ≠ 0) :
    {t : ℕ | (x + t) * z = 0}.Finite := by
  refine Set.Subsingleton.finite ?_
  have key : ∀ s t : ℕ, t < s → (x + s) * z = 0 → (x + t) * z = 0 → False := by
    intro s t hts hs htt
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_lt hts
    apply hz (u + 1) (Nat.succ_pos u)
    have : (x + ((t + u + 1 : ℕ) : R)) * z = (x + t) * z + ((u + 1 : ℕ) : R) * z := by
      push_cast; ring
    rw [hs, htt, zero_add] at this
    exact this.symm
  intro s hs t htt
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key t s h htt hs
  · exact key s t h hs htt

/-- The subring of differences `ι a - ι b` of an embedded semiring. -/
def diffSubring {R : Type} [CommRing R] (ι : S →+* R) : Subring R where
  carrier := {x | ∃ a b : S, x = ι a - ι b}
  mul_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a * c + b * d, a * d + b * c, by simp only [map_add, map_mul]; ring⟩
  one_mem' := ⟨1, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, b, rfl⟩
    exact ⟨b, a, by ring⟩

/-- In a cancellative, torsion-free semiring without the MPSP, some product of
two non-zero differences vanishes in a ring that `S` embeds into. -/
theorem exists_zero_divisors [Nontrivial S] (hc : Cancellative S) (ht : TorsionFree S)
    (h : ¬ MultisetPowerSumProperty S) :
    ∃ (R : Type) (_ : CommRing R) (ι : S →+* R), Function.Injective ι ∧
      ∃ a b c d : S, a ≠ b ∧ c ≠ d ∧ (ι a - ι b) * (ι c - ι d) = 0 := by
  obtain ⟨R, _, ι, hι⟩ := (Lax382186.EmbeddingCharacterisations.cancellative_iff S).1 hc
  refine ⟨R, inferInstance, ι, hι, ?_⟩
  let K := diffSubring ι
  let j : S →+* K := ι.codRestrict K fun s => ⟨s, 0, by simp⟩
  have hj : Function.Injective j := fun x y hxy => hι (congrArg Subtype.val hxy)
  by_contra hno
  have hno' : ∀ a b c d : S, a ≠ b → c ≠ d → (ι a - ι b) * (ι c - ι d) ≠ 0 :=
    fun a b c d hab hcd h0 => hno ⟨a, b, c, d, hab, hcd, h0⟩
  have : NoZeroDivisors K := by
    refine ⟨fun {x y} hxy => ?_⟩
    obtain ⟨x, a, b, rfl⟩ := x
    obtain ⟨y, c, d, rfl⟩ := y
    by_contra hne
    push Not at hne
    refine hno' a b c d (fun hab => hne.1 ?_) (fun hcd => hne.2 ?_) ?_
    · subst hab; exact Subtype.ext (sub_self _)
    · subst hcd; exact Subtype.ext (sub_self _)
    · exact congrArg Subtype.val hxy
  have : Nontrivial K := hj.nontrivial
  have : IsDomain K := NoZeroDivisors.to_isDomain _
  let F := FractionRing K
  have hinj : Function.Injective ((algebraMap K F).comp j) :=
    (IsFractionRing.injective K F).comp hj
  apply h
  refine (Lax382186.EmbeddingCharacterisations.powerSumProperty_iff S).2
    ⟨F, inferInstance, charZero_of_inj_zero fun n hn => ?_, _, hinj⟩
  have h0 : ((algebraMap K F).comp j) (n : S) = ((algebraMap K F).comp j) ((0 : ℕ) : S) := by
    rw [map_natCast, Nat.cast_zero, map_zero]; exact hn
  exact natCast_injective hc ht (hinj h0)

/--
---
conclusion: Lax382186.TwoElementWitness.exists_witness
---
By Prop 3.7 (items 1 and 3), the subring of differences of a ring containing `S` is not a
domain, giving `a ≠ b`, `c ≠ d` with `(a - b)(c - d) = 0`; for a suitable shift `t`, the
multisets `{(a+t)(c+t), (b+t)(d+t)}` and `{(a+t)(d+t), (b+t)(c+t)}` work, since
`x^k - y^k` is divisible by `x - y` and only finitely many `t` are bad.
-/
theorem exists_witness {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) (h : ¬ MultisetPowerSumProperty S) :
    ∃ x₁ x₂ y₁ y₂ : S, x₁ ≠ 0 ∧ x₂ ≠ 0 ∧ y₁ ≠ 0 ∧ y₂ ≠ 0 ∧
      ({x₁, x₂} : Multiset S) ≠ {y₁, y₂} ∧
      ∀ k : ℕ, 1 ≤ k → x₁ ^ k + x₂ ^ k = y₁ ^ k + y₂ ^ k := by
  obtain ⟨R, _, ι, hι, a, b, c, d, hab, hcd, hzero⟩ := exists_zero_divisors hc ht h
  -- non-torsion of the differences
  have hdiff : ∀ {p q : S}, p ≠ q → ∀ n : ℕ, 0 < n → (n : R) * (ι p - ι q) ≠ 0 := by
    intro p q hpq n hn hzero'
    apply hpq
    apply ht n p q hn
    apply hι
    rw [nsmul_eq_mul, nsmul_eq_mul, map_mul, map_mul, map_natCast]
    rw [mul_sub, sub_eq_zero] at hzero'
    exact hzero'
  let bad : Set ℕ :=
    {t | (a + t) * (c + t) = 0} ∪ {t | (b + t) * (d + t) = 0} ∪
      {t | (a + t) * (d + t) = 0} ∪ {t | (b + t) * (c + t) = 0} ∪
      {t | (ι a + t) * (ι c - ι d) = 0} ∪ {t | (ι c + t) * (ι a - ι b) = 0}
  have hbad : bad.Finite :=
    ((((((finite_roots hc ht a c).union (finite_roots hc ht b d)).union
      (finite_roots hc ht a d)).union (finite_roots hc ht b c)).union
      (finite_roots_linear _ _ (hdiff hcd))).union (finite_roots_linear _ _ (hdiff hab)))
  obtain ⟨t, ht'⟩ := hbad.infinite_compl.nonempty
  simp only [bad, Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or] at ht'
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := ht'
  refine ⟨(a + t) * (c + t), (b + t) * (d + t), (a + t) * (d + t), (b + t) * (c + t),
    h1, h2, h3, h4, ?_, ?_⟩
  · intro heq
    have hx : (a + t) * (c + t) ∈ ({(a + t) * (d + t), (b + t) * (c + t)} : Multiset S) :=
      heq ▸ Multiset.mem_cons_self _ _
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with hx | hx
    · apply h5
      have := congrArg ι hx
      simp only [map_mul, map_add, map_natCast] at this
      have e : (ι a + t) * (ι c - ι d) = (ι a + t) * (ι c + t) - (ι a + t) * (ι d + t) := by ring
      rw [e, this, sub_self]
    · apply h6
      have := congrArg ι hx
      simp only [map_mul, map_add, map_natCast] at this
      have e : (ι c + t) * (ι a - ι b) = (ι a + t) * (ι c + t) - (ι b + t) * (ι c + t) := by ring
      rw [e, this, sub_self]
  · intro k _
    apply hι
    simp only [map_add, map_pow, map_mul, map_natCast]
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (ι a + t) (ι b + t) k
    obtain ⟨r, hr⟩ := sub_dvd_pow_sub_pow (ι c + t) (ι d + t) k
    have e1 : (ι a + t - (ι b + t)) = ι a - ι b := by ring
    have e2 : (ι c + t - (ι d + t)) = ι c - ι d := by ring
    rw [e1] at hq
    rw [e2] at hr
    rw [← sub_eq_zero]
    have : ((ι a + t) * (ι c + t)) ^ k + ((ι b + t) * (ι d + t)) ^ k -
        (((ι a + t) * (ι d + t)) ^ k + ((ι b + t) * (ι c + t)) ^ k) =
        ((ι a + t) ^ k - (ι b + t) ^ k) * ((ι c + t) ^ k - (ι d + t) ^ k) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    rw [this, hq, hr]
    calc (ι a - ι b) * q * ((ι c - ι d) * r) = (ι a - ι b) * (ι c - ι d) * (q * r) := by ring
      _ = 0 := by rw [hzero, zero_mul]

end Lax382186Proofs.TwoElementWitness
