import Lax382186.EmbeddingCharacterisations
import Lax382186.PowerSumImpliesCancellative
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Ring.GeomSum

namespace Lax382186Proofs.EmbeddingCharacterisations

open Lax382186.SemiringProperties Lax382186.Embeddings

/-! ### The Grothendieck ring of a commutative semiring -/

section Grothendieck

variable (S : Type) [CommSemiring S]

/-- Formal differences `a - b` are identified when `a + d + k = c + b + k` for some `k`
(for cancellative `S`, this is the paper's relation `a + d = c + b`). -/
def grothSetoid : Setoid (S × S) where
  r p q := ∃ k : S, p.1 + q.2 + k = q.1 + p.2 + k
  iseqv := by
    refine ⟨fun p => ⟨0, rfl⟩, fun ⟨k, hk⟩ => ⟨k, hk.symm⟩, ?_⟩
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨e, f⟩ ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨c + d + k + l, ?_⟩
    simp only at hk hl ⊢
    calc a + f + (c + d + k + l) = (a + d + k) + (c + f + l) := by ring
      _ = (c + b + k) + (e + d + l) := by rw [hk, hl]
      _ = e + b + (c + d + k + l) := by ring

/-- The Grothendieck ring of `S`: formal differences of elements of `S`. -/
def Groth : Type := Quotient (grothSetoid S)

variable {S}

/-- The class of the formal difference `p.1 - p.2`. -/
def mk (p : S × S) : Groth S := Quotient.mk (grothSetoid S) p

theorem mk_eq_mk {p q : S × S} : mk p = mk q ↔ ∃ k : S, p.1 + q.2 + k = q.1 + p.2 + k :=
  Quotient.eq (r := grothSetoid S)

theorem mk_surjective : Function.Surjective (mk : S × S → Groth S) :=
  Quotient.mk_surjective

private theorem ind {P : Groth S → Prop} (h : ∀ a b, P (mk (a, b))) : ∀ x, P x := by
  intro x
  obtain ⟨⟨a, b⟩, rfl⟩ := mk_surjective x
  exact h a b

instance : Zero (Groth S) := ⟨mk (0, 0)⟩
instance : One (Groth S) := ⟨mk (1, 0)⟩

instance : Add (Groth S) where
  add := Quotient.map₂ (fun p q => (p.1 + q.1, p.2 + q.2)) <| by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k, hk⟩ ⟨c, d⟩ ⟨c', d'⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    simp only at hk hl ⊢
    calc a + c + (b' + d') + (k + l) = (a + b' + k) + (c + d' + l) := by ring
      _ = (a' + b + k) + (c' + d + l) := by rw [hk, hl]
      _ = _ := by ring

instance : Neg (Groth S) where
  neg := Quotient.map (fun p => (p.2, p.1)) <| by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simp only at hk ⊢
    calc b + a' + k = a' + b + k := by ring
      _ = a + b' + k := hk.symm
      _ = _ := by ring

private theorem mul_wd (a b a' b' c d : S) (k : S) (hk : a + b' + k = a' + b + k) :
    (a * c + b * d) + (a' * d + b' * c) + (k * c + k * d) =
      (a' * c + b' * d) + (a * d + b * c) + (k * c + k * d) :=
  calc _ = (a + b' + k) * c + (a' + b + k) * d := by ring
    _ = (a' + b + k) * c + (a + b' + k) * d := by rw [hk]
    _ = _ := by ring

instance : Mul (Groth S) where
  mul := Quotient.map₂ (fun p q => (p.1 * q.1 + p.2 * q.2, p.1 * q.2 + p.2 * q.1)) <| by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨k, hk⟩ ⟨c, d⟩ ⟨c', d'⟩ ⟨l, hl⟩
    simp only at hk hl ⊢
    -- change the first factor, then the second
    have h1 := mul_wd a b a' b' c d k hk
    have h2 := mul_wd c d c' d' a' b' l hl
    refine ⟨k * c + k * d + (l * a' + l * b') + (a' * d + b' * c) + (a' * c + b' * d), ?_⟩
    calc a * c + b * d + (a' * d' + b' * c') +
          (k * c + k * d + (l * a' + l * b') + (a' * d + b' * c) + (a' * c + b' * d))
        = ((a * c + b * d) + (a' * d + b' * c) + (k * c + k * d)) +
          ((c * a' + d * b') + (c' * b' + d' * a') + (l * a' + l * b')) := by ring
      _ = ((a' * c + b' * d) + (a * d + b * c) + (k * c + k * d)) +
          ((c' * a' + d' * b') + (c * b' + d * a') + (l * a' + l * b')) := by rw [h1, h2]
      _ = _ := by ring

@[simp] theorem mk_zero : (0 : Groth S) = mk (0, 0) := rfl
@[simp] theorem mk_one : (1 : Groth S) = mk (1, 0) := rfl
@[simp] theorem mk_add (a b c d : S) : mk (a, b) + mk (c, d) = mk (a + c, b + d) := rfl
@[simp] theorem mk_neg (a b : S) : -mk (a, b) = mk (b, a) := rfl
@[simp] theorem mk_mul (a b c d : S) :
    mk (a, b) * mk (c, d) = mk (a * c + b * d, a * d + b * c) := rfl

private theorem mk_congr {a b c d : S} (h1 : a = c) (h2 : b = d) : mk (a, b) = mk (c, d) := by
  rw [h1, h2]

instance : CommRing (Groth S) where
  add_assoc := ind fun a b => ind fun c d => ind fun e f => by
    simp only [mk_add]; exact mk_congr (add_assoc ..) (add_assoc ..)
  zero_add := ind fun a b => by simp only [mk_zero, mk_add, zero_add]
  add_zero := ind fun a b => by simp only [mk_zero, mk_add, add_zero]
  add_comm := ind fun a b => ind fun c d => by
    simp only [mk_add]; exact mk_congr (add_comm ..) (add_comm ..)
  mul_assoc := ind fun a b => ind fun c d => ind fun e f => by
    simp only [mk_mul]; exact mk_congr (by ring) (by ring)
  one_mul := ind fun a b => by simp only [mk_one, mk_mul]; exact mk_congr (by ring) (by ring)
  mul_one := ind fun a b => by simp only [mk_one, mk_mul]; exact mk_congr (by ring) (by ring)
  zero_mul := ind fun a b => by simp only [mk_zero, mk_mul]; exact mk_congr (by ring) (by ring)
  mul_zero := ind fun a b => by simp only [mk_zero, mk_mul]; exact mk_congr (by ring) (by ring)
  left_distrib := ind fun a b => ind fun c d => ind fun e f => by
    simp only [mk_mul, mk_add]; exact mk_congr (by ring) (by ring)
  right_distrib := ind fun a b => ind fun c d => ind fun e f => by
    simp only [mk_mul, mk_add]; exact mk_congr (by ring) (by ring)
  mul_comm := ind fun a b => ind fun c d => by
    simp only [mk_mul]; exact mk_congr (by ring) (by ring)
  neg_add_cancel := ind fun a b => by
    simp only [mk_neg, mk_add, mk_zero]
    exact mk_eq_mk.2 ⟨0, by simp only [add_zero, zero_add]; exact add_comm _ _⟩
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The canonical map `S → Groth S`, `a ↦ a - 0`. -/
def iota : S →+* Groth S where
  toFun a := mk (a, 0)
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by simp only [mk_add, add_zero]
  map_mul' a b := by simp only [mk_mul]; exact mk_congr (by ring) (by ring)

theorem mk_eq_iota_sub (a b : S) : mk (a, b) = iota a - iota b := by
  change mk (a, b) = mk (a, 0) + mk (0, b)
  simp only [mk_add, add_zero, zero_add]

theorem exists_eq_iota_sub (x : Groth S) : ∃ a b : S, x = iota a - iota b := by
  obtain ⟨⟨a, b⟩, rfl⟩ := mk_surjective x
  exact ⟨a, b, mk_eq_iota_sub a b⟩

theorem iota_injective (hc : Cancellative S) : Function.Injective (iota : S →+* Groth S) := by
  intro a b h
  obtain ⟨k, hk⟩ := mk_eq_mk.1 h
  simp only [add_zero] at hk
  exact hc a b k hk

/-- For cancellative, torsion-free `S`, multiplication by a nonzero integer is injective
on `Groth S`. -/
theorem int_mul_eq_zero (hc : Cancellative S) (ht : TorsionFree S) {z : ℤ} (hz : z ≠ 0)
    {x : Groth S} (h : (z : Groth S) * x = 0) : x = 0 := by
  have hnat : ∀ n : ℕ, 0 < n → (n : Groth S) * x = 0 → x = 0 := by
    intro n hn h
    obtain ⟨a, b, rfl⟩ := exists_eq_iota_sub x
    have h' : iota (n • a) = iota (n • b) := by
      rw [map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
      rw [mul_sub, sub_eq_zero] at h
      exact h
    rw [ht n a b hn (iota_injective hc h'), sub_self]
  rcases Int.natAbs_eq z with hz' | hz'
  · rw [hz', Int.cast_natCast] at h
    exact hnat _ (Int.natAbs_pos.2 hz) h
  · rw [hz', Int.cast_neg, Int.cast_natCast, neg_mul, neg_eq_zero] at h
    exact hnat _ (Int.natAbs_pos.2 hz) h

end Grothendieck

/--
---
conclusion: Lax382186.EmbeddingCharacterisations.cancellative_iff
---
(⇒) `S` embeds into its Grothendieck ring of formal differences `a - b`.
(⇐) Cancel `f c` in the ring and use injectivity of the embedding `f`.
-/
theorem cancellative_iff (S : Type) [CommSemiring S] :
    Cancellative S ↔ EmbedsIntoRing S := by
  constructor
  · intro hc
    exact ⟨Groth S, inferInstance, iota, iota_injective hc⟩
  · rintro ⟨R, _, f, hf⟩ a b c h
    apply hf
    have := congrArg f h
    rw [map_add, map_add] at this
    exact add_right_cancel this

/--
---
conclusion: Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff
---
(⇒) Localise the Grothendieck ring at the nonzero integers; since it is torsion-free these
are non-zero-divisors, so the localisation map is injective, and the universal property of
`ℚ` as the fraction field of `ℤ` makes the localisation a `ℚ`-algebra.
(⇐) Cancellativity by item 1; torsion-freeness since `n` is invertible in a `ℚ`-algebra.
-/
theorem cancellative_torsionFree_iff (S : Type) [CommSemiring S] :
    Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S := by
  constructor
  · rintro ⟨hc, ht⟩
    let T : Submonoid (Groth S) := (nonZeroDivisors ℤ).map (Int.castRingHom (Groth S))
    have hT : T ≤ nonZeroDivisors (Groth S) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_nonZeroDivisors_iff_left]
      intro x hx
      exact int_mul_eq_zero hc ht (mem_nonZeroDivisors_iff_ne_zero.1 hz) hx
    let A := Localization T
    let g : ℤ →+* A := (algebraMap (Groth S) A).comp (Int.castRingHom (Groth S))
    have hg : ∀ y : nonZeroDivisors ℤ, IsUnit (g y) := fun y =>
      IsLocalization.map_units A (⟨_, Submonoid.mem_map_of_mem _ y.2⟩ : T)
    let q : ℚ →+* A := IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) hg
    exact ⟨A, inferInstance, q.toAlgebra, (algebraMap (Groth S) A).comp iota,
      (IsLocalization.injective A hT).comp (iota_injective hc)⟩
  · rintro ⟨A, _, _, f, hf⟩
    have hc : Cancellative S :=
      (Lax382186.EmbeddingCharacterisations.cancellative_iff S).2 ⟨A, inferInstance, f, hf⟩
    refine ⟨hc, fun n a b hn h => hf ?_⟩
    have h' := congrArg f h
    rw [map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ] at h'
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
    simpa [smul_smul, inv_mul_cancel₀ hn'] using congrArg (fun x : A => (n : ℚ)⁻¹ • x) h'

/-! ### Item 3 -/

/-- Equality of two-element multisets. -/
theorem pair_eq_pair {α : Type} {x y z w : α} (h : ({x, y} : Multiset α) = {z, w}) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  have hx : x ∈ ({z, w} : Multiset α) := h ▸ Multiset.mem_cons_self _ _
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · left
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
    exact ⟨rfl, h⟩
  · right
    rw [Multiset.pair_comm z x] at h
    simp only [Multiset.insert_eq_cons, Multiset.cons_inj_right, Multiset.singleton_inj] at h
    exact ⟨rfl, h⟩

/-- Under the MPSP, `{x, y} = {z, w}` as soon as all power sums agree. -/
theorem pair_of_powers {S : Type} [CommSemiring S] (hp : MultisetPowerSumProperty S)
    {x y z w : S} (h : ∀ k : ℕ, x ^ k + y ^ k = z ^ k + w ^ k) :
    (x = z ∧ y = w) ∨ (x = w ∧ y = z) := by
  apply pair_eq_pair
  by_contra hne
  obtain ⟨k, hk⟩ := hp _ _ hne
  apply hk
  simpa using h k

section Domain

variable {S : Type} [CommSemiring S]

/-- Multiplicative cancellativity in a semiring with the MPSP. -/
theorem mul_cancel (hp : MultisetPowerSumProperty S) (hc : Cancellative S) {a c d : S}
    (h : a * c = a * d) : a = 0 ∨ c = d := by
  have hcd : ∀ j : ℕ, (iota a : Groth S) * iota c ^ j = iota a * iota d ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h' : (iota a : Groth S) * iota c = iota a * iota d := by
        rw [← map_mul, ← map_mul, h]
      calc (iota a : Groth S) * iota c ^ (j + 1) = (iota a * iota c ^ j) * iota c := by ring
        _ = iota d ^ j * (iota a * iota c) := by rw [ih]; ring
        _ = _ := by rw [h']; ring
  have hk : ∀ k : ℕ, (a + c) ^ k + d ^ k = (a + d) ^ k + c ^ k := by
    intro k
    apply iota_injective hc
    simp only [map_add, map_pow]
    rw [add_pow, add_pow, Finset.sum_range_succ', Finset.sum_range_succ']
    have : ∀ m ∈ Finset.range k,
        (iota a : Groth S) ^ (m + 1) * iota c ^ (k - (m + 1)) * (k.choose (m + 1) : Groth S) =
          iota a ^ (m + 1) * iota d ^ (k - (m + 1)) * (k.choose (m + 1) : Groth S) := by
      intro m _
      rw [pow_succ, mul_assoc (iota a ^ m), hcd, ← mul_assoc]
    rw [Finset.sum_congr rfl this]
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    ring
  rcases pair_of_powers hp hk with ⟨h1, _⟩ | ⟨h1, _⟩
  · right
    exact hc c d a (by rw [add_comm c, add_comm d]; exact h1)
  · left
    exact hc a 0 c (by rw [zero_add]; exact h1)

theorem noZeroDivisors (hp : MultisetPowerSumProperty S) (hc : Cancellative S) :
    NoZeroDivisors (Groth S) := by
  refine ⟨fun {x y} hxy => ?_⟩
  obtain ⟨a, b, rfl⟩ := exists_eq_iota_sub x
  obtain ⟨c, d, rfl⟩ := exists_eq_iota_sub y
  have hk : ∀ k : ℕ, (a * c) ^ k + (b * d) ^ k = (a * d) ^ k + (b * c) ^ k := by
    intro k
    apply iota_injective hc
    obtain ⟨p, hp⟩ := sub_dvd_pow_sub_pow (iota a : Groth S) (iota b) k
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow (iota c : Groth S) (iota d) k
    have h0 : ((iota a : Groth S) ^ k - iota b ^ k) * (iota c ^ k - iota d ^ k) = 0 := by
      rw [hp, hq]
      calc (iota a - iota b) * p * ((iota c - iota d) * q) =
          ((iota a - iota b) * (iota c - iota d)) * (p * q) := by ring
        _ = 0 := by rw [hxy, zero_mul]
    simp only [map_add, map_pow, map_mul]
    rw [← sub_eq_zero, ← h0]
    ring
  have ha : ∀ {u v : S}, u = v → (iota u : Groth S) - iota v = 0 := fun h => by
    rw [h, sub_self]
  rcases pair_of_powers hp hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases mul_cancel hp hc h1 with rfl | hcd
    · rcases mul_cancel hp hc h2.symm with rfl | hdc
      · exact Or.inl (ha rfl)
      · exact Or.inr (ha hdc)
    · exact Or.inr (ha hcd)
  · rw [mul_comm a, mul_comm b c] at h1
    rw [mul_comm b, mul_comm a d] at h2
    rcases mul_cancel hp hc h1 with rfl | hab
    · rcases mul_cancel hp hc h2 with rfl | hba
      · exact Or.inr (ha rfl)
      · exact Or.inl (ha hba.symm)
    · exact Or.inl (ha hab)

end Domain

/-- In a field of characteristic `0`, a finite multiset is determined by its power sums. -/
theorem eq_of_powerSums_eq {K : Type} [Field K] [CharZero K] (A B : Multiset K)
    (h : ∀ k : ℕ, (A.map (· ^ k)).sum = (B.map (· ^ k)).sum) : A = B := by
  classical
  set s := (A + B).toFinset with hs
  have key : ∀ M : Multiset K, M.toFinset ⊆ s →
      ∀ k : ℕ, (M.map (· ^ k)).sum = ∑ x ∈ s, (M.count x : K) * x ^ k := by
    intro M hM k
    rw [Finset.sum_multiset_map_count, Finset.sum_subset hM]
    · exact Finset.sum_congr rfl fun x _ => nsmul_eq_mul _ _
    · intro x _ hx
      rw [Multiset.count_eq_zero.2 (by simpa using hx), zero_smul]
  have hA : A.toFinset ⊆ s := by
    intro x hx; simp only [hs, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inl hx
  have hB : B.toFinset ⊆ s := by
    intro x hx; simp only [hs, Multiset.mem_toFinset, Multiset.mem_add] at hx ⊢; exact Or.inr hx
  let e : Fin s.card ≃ s := s.equivFin.symm
  let f : Fin s.card → K := fun j => (e j : K)
  let v : Fin s.card → K := fun j => (A.count (e j : K) : K) - B.count (e j : K)
  have hf : Function.Injective f := Subtype.val_injective.comp e.injective
  have hv : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf
    intro i
    let g : K → K := fun x => ((A.count x : K) - B.count x) * x ^ (i : ℕ)
    calc ∑ j, v j * f j ^ (i : ℕ) = ∑ j, g (e j) := rfl
      _ = ∑ x : s, g x := e.sum_comp (fun x : s => g x)
      _ = ∑ x ∈ s, g x := Finset.sum_coe_sort s g
      _ = 0 := by
        simp only [g, sub_mul, Finset.sum_sub_distrib]
        rw [← key A hA, ← key B hB, h, sub_self]
  refine Multiset.ext' fun x => ?_
  by_cases hx : x ∈ s
  · have := congrFun hv (e.symm ⟨x, hx⟩)
    simp only [v, Equiv.apply_symm_apply, Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · simp only [hs, Multiset.mem_toFinset, Multiset.mem_add, not_or] at hx
    rw [Multiset.count_eq_zero.2 hx.1, Multiset.count_eq_zero.2 hx.2]

/--
---
conclusion: Lax382186.EmbeddingCharacterisations.powerSumProperty_iff
---
(⇒) By Prop 3.5, `S` is cancellative and torsion-free; the MPSP makes the Grothendieck ring
an integral domain, and its fraction field has characteristic `0` by torsion-freeness.
(⇐) In a field of characteristic `0` a multiset is determined by its power sums
(Vandermonde argument on the multiplicity differences); pull back along the embedding.
-/
theorem powerSumProperty_iff (S : Type) [CommSemiring S] :
    MultisetPowerSumProperty S ↔ EmbedsIntoCharZeroField S := by
  constructor
  · intro hp
    -- the MPSP fails in the trivial semiring (`∅` vs `{0}`), so `S` is nontrivial
    have : Nontrivial S := by
      refine ⟨⟨0, 1, fun h01 => ?_⟩⟩
      obtain ⟨k, hk⟩ := hp 0 {0} (Multiset.singleton_ne_zero 0).symm
      have := subsingleton_of_zero_eq_one h01
      exact hk (Subsingleton.elim _ _)
    obtain ⟨hc, ht⟩ := Lax382186.PowerSumImpliesCancellative.cancellative_and_torsionFree hp
    have : NoZeroDivisors (Groth S) := noZeroDivisors hp hc
    have : Nontrivial (Groth S) := (iota_injective hc).nontrivial
    have : IsDomain (Groth S) := NoZeroDivisors.to_isDomain _
    let K := FractionRing (Groth S)
    have hinj : Function.Injective ((algebraMap (Groth S) K).comp iota) :=
      (IsFractionRing.injective (Groth S) K).comp (iota_injective hc)
    refine ⟨K, inferInstance, charZero_of_inj_zero fun n hn => ?_, _, hinj⟩
    have h0 : ((algebraMap (Groth S) K).comp iota) (n : S) =
        ((algebraMap (Groth S) K).comp iota) 0 := by
      rw [map_natCast, map_zero]; exact hn
    have h1 := hinj h0
    by_contra hne
    apply one_ne_zero (α := S)
    exact ht n 1 0 (Nat.pos_of_ne_zero hne) (by rw [nsmul_one, smul_zero]; exact h1)
  · rintro ⟨K, _, _, f, hf⟩ A B hAB
    by_contra hall
    push Not at hall
    apply hAB
    apply Multiset.map_injective hf
    apply eq_of_powerSums_eq
    intro k
    have hk := congrArg f (hall k)
    simpa [map_multiset_sum, Multiset.map_map, Function.comp_def] using hk

end Lax382186Proofs.EmbeddingCharacterisations
