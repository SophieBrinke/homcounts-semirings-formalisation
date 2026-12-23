import Lax382186.PartitionInversion
import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax382186Proofs.PartitionInversion

open Finset Equiv Equiv.Perm Lax382186.PartitionInversion
open scoped Classical

/-! ### Finiteness of the partition lattice -/

/-- There are only finitely many partitions of a finite set. -/
theorem finite_setoid (A : Type) [Finite A] : Finite (Setoid A) :=
  Finite.of_injective (fun s : Setoid A => s.r) fun s t h =>
    Setoid.ext fun a b => by
      rw [show s.r = t.r from h]

/-! ### Part (1): kernel factorisation -/

section part1

variable {A I M : Type} [Fintype A] [Fintype I] [DecidableEq A] [DecidableEq I] [AddCommGroup M]

/-- The maps `A → I` with kernel `π` are exactly the maps `h ∘ [·]_π` with `h` injective. -/
theorem sum_injective_quotient (π : Setoid A) (p : (A → I) → M) :
    ∑ᶠ (h : Quotient π → I) (_ : Function.Injective h), p (h ∘ Quotient.mk π) =
      ∑ h ∈ univ.filter (fun h : A → I => Setoid.ker h = π), p h := by
  classical
  have : Fintype (Quotient π) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_if]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun h _ => h ∘ Quotient.mk π) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh ⊢
    ext a b
    rw [Setoid.ker_def]
    simp only [Function.comp_apply]
    rw [hh.eq_iff, Quotient.eq]
  · intro h₁ _ h₂ _ hh
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact congrFun hh a
  · intro h hh
    simp only [mem_filter, mem_univ, true_and] at hh
    refine ⟨Quotient.lift h fun a b hab => ?_, ?_, ?_⟩
    · rw [← hh] at hab; exact hab
    · refine Finset.mem_filter.2 ⟨mem_univ _, ?_⟩
      intro q₁ q₂
      induction q₁ using Quotient.inductionOn
      induction q₂ using Quotient.inductionOn
      intro e
      apply Quotient.sound
      rw [← hh]
      exact e
    · rfl
  · intro _ _; rfl

end part1

/--
---
conclusion: Lax382186.PartitionInversion.sum_eq_sum_injective
---
Group the maps `h : A → I` by their kernel `π`; those with kernel `π` are exactly
the maps `h' ∘ [·]_π` with `h'` injective on the blocks.
-/
theorem sum_eq_sum_injective {A I M : Type} [Finite A] [Finite I] [AddCommGroup M]
    (p : (A → I) → M) :
    ∑ᶠ h : A → I, p h =
      ∑ᶠ π : Setoid A, ∑ᶠ (h : Quotient π → I) (_ : Function.Injective h),
        p (h ∘ Quotient.mk π) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite I
  have := finite_setoid A
  let := Fintype.ofFinite (Setoid A)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [sum_injective_quotient]
  exact (Finset.sum_fiberwise univ (fun h : A → I => Setoid.ker h) p).symm

/-! ### Part (2): signed permutations

We write `μ_π = ∑_{g : orbits(g) = π} sign g` (the permutations whose cycles are the
blocks of `π` are products of one full cycle per block) and use the sign-reversing
involution `g ↦ (a b) * g` to evaluate `∑_{g : h ∘ g = h} sign g = [h injective]`. -/

section perm

variable {B : Type} [Fintype B] [DecidableEq B]

omit [Fintype B] [DecidableEq B] in
/-- If `h ∘ g = h` then `h ∘ g^n = h`. -/
theorem comp_pow_eq {I : Type} (h : B → I) (g : Perm B) (hg : h ∘ g = h) (a : B) (n : ℕ) :
    h ((g ^ n) a) = h a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, ih]
    exact congrFun hg a

omit [DecidableEq B] in
/-- A map invariant under `g` is constant on the cycles of `g`. -/
theorem sameCycle_eq {I : Type} (h : B → I) (g : Perm B) (hg : h ∘ g = h) {a b : B}
    (hab : g.SameCycle a b) : h a = h b := by
  obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
  exact (comp_pow_eq h g hg a n).symm

/-- The signed count of the permutations preserving `h` is `1` if `h` is injective
and `0` otherwise. -/
theorem sum_sign_fix {I : Type} (h : B → I) :
    ∑ g ∈ univ.filter (fun g : Perm B => h ∘ g = h), (sign g : ℤ) =
      if Function.Injective h then 1 else 0 := by
  split_ifs with hinj
  · rw [Finset.sum_eq_single_of_mem 1]
    · simp
    · simp
    · intro g hg hne
      exfalso; apply hne
      simp only [mem_filter, mem_univ, true_and] at hg
      ext a; exact hinj (congrFun hg a)
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨a, b, hab, hne⟩ := hinj
    have hswap : h ∘ swap a b = h := by
      funext y
      simp only [Function.comp_apply, swap_apply_def]
      split_ifs with h1 h2
      · rw [h1, hab]
      · rw [h2, hab]
      · rfl
    have key : ∑ g ∈ univ.filter (fun g : Perm B => h ∘ g = h), (sign g : ℤ) =
        -∑ g ∈ univ.filter (fun g : Perm B => h ∘ g = h), (sign g : ℤ) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_nbij' (fun g => swap a b * g) (fun g => swap a b * g) ?_ ?_ ?_ ?_ ?_
      · intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        rw [Perm.coe_mul, ← Function.comp_assoc, hswap, hg]
      · intro g hg
        simp only [mem_filter, mem_univ, true_and] at hg ⊢
        rw [Perm.coe_mul, ← Function.comp_assoc, hswap, hg]
      · intro g _; exact swap_mul_self_mul a b g
      · intro g _; exact swap_mul_self_mul a b g
      · intro g _
        simp [sign_mul, sign_swap hne]
    omega

/-- For `|B| ≥ 2`, the permutations with a single orbit are the cycles of length `|B|`. -/
theorem full_iff_cycleType (hB : 2 ≤ Fintype.card B) (f : Perm B) :
    (∀ x y, f.SameCycle x y) ↔ f.cycleType = {Fintype.card B} := by
  have : Nontrivial B := Fintype.one_lt_card_iff_nontrivial.1 hB
  constructor
  · intro H
    have hsupp : ∀ z, f z ≠ z := by
      intro z hz
      obtain ⟨w, hw⟩ := exists_ne z
      obtain ⟨n, hn⟩ := H z w
      exact hw (hn ▸ (zpow_apply_eq_self_of_apply_eq_self hz n))
    obtain ⟨x⟩ : Nonempty B := inferInstance
    have hcyc : f.IsCycle := ⟨x, hsupp x, fun y _ => H x y⟩
    have : f.support = univ := by
      ext z; simp [mem_support, hsupp z]
    rw [hcyc.cycleType, this, card_univ]
  · intro H y z
    have hsum := sum_cycleType f
    rw [H, Multiset.sum_singleton] at hsum
    have hsupp : f.support = univ := eq_univ_of_card _ hsum.symm
    have hcyc : f.IsCycle := card_cycleType_eq_one.1 (by rw [H]; rfl)
    exact hcyc.sameCycle (mem_support.1 (hsupp ▸ mem_univ _))
      (mem_support.1 (hsupp ▸ mem_univ _))

/-- The signed count of the permutations of a nonempty `k`-set with a single orbit is
`(-1)^(k-1) (k-1)!`. -/
theorem sum_sign_full (hB : 1 ≤ Fintype.card B) :
    ∑ f ∈ univ.filter (fun f : Perm B => ∀ x y, f.SameCycle x y), (sign f : ℤ) =
      (-1) ^ (Fintype.card B - 1) * ((Fintype.card B - 1).factorial : ℤ) := by
  rcases hB.eq_or_lt with h1 | h2
  · have : Subsingleton B := Fintype.card_le_one_iff_subsingleton.1 h1.ge
    have : univ.filter (fun f : Perm B => ∀ x y, f.SameCycle x y) = {1} := by
      ext f
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro _; exact Subsingleton.elim _ _
      · intro _ x y; rw [Subsingleton.elim x y]
    rw [this, sum_singleton, ← h1]
    simp
  · rw [Finset.filter_congr (fun f _ => full_iff_cycleType h2 f)]
    rw [Finset.sum_congr rfl (g := fun _ => ((-1) ^ (Fintype.card B - 1) : ℤ))]
    · rw [sum_const, nsmul_eq_mul]
      have hc := card_of_cycleType_singleton (α := B) h2 le_rfl
      rw [Nat.choose_self, mul_one] at hc
      rw [show (#(univ.filter fun f : Perm B => f.cycleType = {Fintype.card B})) =
          (Fintype.card B - 1).factorial from by rw [← hc]]
      ring
    · intro f hf
      simp only [mem_filter, mem_univ, true_and] at hf
      rw [sign_of_cycleType, hf, Multiset.sum_singleton, Multiset.card_singleton]
      push_cast
      obtain ⟨k, hk⟩ : ∃ k, Fintype.card B = k + 2 := ⟨Fintype.card B - 2, by omega⟩
      rw [hk, show k + 2 - 1 = k + 1 by omega]
      ring

/-- The sign of `sigmaCongrRight` is the product of the signs. -/
theorem sign_sigmaCongrRight {ι : Type} [Fintype ι] [DecidableEq ι] {β : ι → Type}
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] (F : ∀ i, Perm (β i)) :
    sign (Perm.sigmaCongrRight F) = ∏ i, sign (F i) := by
  have hsingle : ∀ i (f : Perm (β i)),
      sign (Perm.sigmaCongrRight (Pi.mulSingle i f)) = sign f := by
    intro i f
    symm
    refine sign_bij (fun x _ => (⟨i, x⟩ : Σ j, β j)) ?_ ?_ ?_
    · intro x _ _
      simp [Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight]
    · intro x₁ x₂ _ _ h
      simpa using h
    · rintro ⟨j, y⟩ hy
      by_cases hj : j = i
      · subst hj
        refine ⟨y, ?_, rfl⟩
        intro hfy; apply hy; simp [Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight, hfy]
      · exact absurd (by simp [Equiv.Perm.sigmaCongrRight, Equiv.sigmaCongrRight, Pi.mulSingle_eq_of_ne hj]) hy
  let G : (∀ i, Perm (β i)) →* ℤˣ := ∏ i, sign.comp (Pi.evalMonoidHom (fun i => Perm (β i)) i)
  have hG : ∀ F, G F = ∏ i, sign (F i) := fun F => by
    simp [G, MonoidHom.finsetProd_apply]
  have key : sign.comp (Perm.sigmaCongrRightHom β) = G := by
    refine MonoidHom.pi_ext fun i x => ?_
    rw [hG, MonoidHom.comp_apply, Finset.prod_eq_single i]
    · simpa using hsingle i x
    · intro j _ hj; simp [Pi.mulSingle_eq_of_ne hj]
    · simp
  have := DFunLike.congr_fun key F
  rw [hG] at this
  exact this

end perm

section decomp

variable {A : Type} [Fintype A] [DecidableEq A] (π : Setoid A)

/-- The block `P` of `π`, as a type. -/
abbrev Blk (P : Quotient π) := {a : A // Quotient.mk π a = P}

/-- Assemble a permutation of `A` from permutations of the blocks of `π`. -/
def assemble (F : ∀ P : Quotient π, Perm (Blk π P)) : Perm A :=
  (Equiv.sigmaFiberEquiv (Quotient.mk π)).permCongr (Perm.sigmaCongrRight F)

omit [Fintype A] [DecidableEq A] in
theorem assemble_apply_val (F : ∀ P : Quotient π, Perm (Blk π P)) {P : Quotient π}
    (x : Blk π P) : assemble π F x.1 = (F P x).1 := by
  obtain ⟨v, rfl⟩ := x; rfl

omit [Fintype A] [DecidableEq A] in
theorem assemble_pow_apply_val (F : ∀ P : Quotient π, Perm (Blk π P)) {P : Quotient π}
    (x : Blk π P) (n : ℕ) : (assemble π F ^ n) x.1 = ((F P ^ n) x).1 := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, Perm.mul_apply, assemble_apply_val, ih, pow_succ, Perm.mul_apply]

theorem sign_assemble (F : ∀ P : Quotient π, Perm (Blk π P)) :
    sign (assemble π F) = ∏ P, sign (F P) := by
  rw [assemble, sign_permCongr, sign_sigmaCongrRight]

/-- Restrict a block-preserving permutation to a block. -/
def restrict (g : Perm A) (hg : ∀ a, Quotient.mk π (g a) = Quotient.mk π a)
    (P : Quotient π) : Perm (Blk π P) :=
  g.subtypePerm fun a => by rw [hg a]

omit [Fintype A] [DecidableEq A] in
theorem preserve_of {g : Perm A} (hg : SameCycle.setoid g = π) (a : A) :
    Quotient.mk π (g a) = Quotient.mk π a := by
  apply Quotient.sound
  change π.r (g a) a
  rw [← hg]
  exact sameCycle_apply_left.2 (SameCycle.refl _ _)

/-- Signed count of the permutations whose orbit partition is `π`. -/
theorem sum_sign_orbit :
    ∑ g ∈ univ.filter (fun g : Perm A => SameCycle.setoid g = π), (sign g : ℤ) =
      ∏ P : Quotient π,
        ∑ f ∈ univ.filter (fun f : Perm (Blk π P) => ∀ x y, f.SameCycle x y), (sign f : ℤ) := by
  rw [Finset.prod_univ_sum]
  symm
  refine Finset.sum_bij' (fun F _ => assemble π F)
    (fun g hg => restrict π g (preserve_of π (mem_filter.1 hg).2)) ?_ ?_ ?_ ?_ ?_
  · intro F hF
    rw [Fintype.mem_piFinset] at hF
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    ext a b
    change (assemble π F).SameCycle a b ↔ π.r a b
    constructor
    · intro hab
      obtain ⟨n, -, rfl⟩ := hab.exists_pow_eq'
      have := assemble_pow_apply_val π F (⟨a, rfl⟩ : Blk π (Quotient.mk π a)) n
      apply Quotient.exact
      rw [this]
      exact ((F _ ^ n) ⟨a, rfl⟩).2.symm
    · intro hab
      have hb : Quotient.mk π b = Quotient.mk π a := (Quotient.sound hab).symm
      have hfull := (mem_filter.1 (hF (Quotient.mk π a))).2
        (⟨a, rfl⟩ : Blk π (Quotient.mk π a)) ⟨b, hb⟩
      obtain ⟨n, -, hn⟩ := hfull.exists_pow_eq'
      refine ⟨n, ?_⟩
      rw [zpow_natCast]
      have := assemble_pow_apply_val π F (⟨a, rfl⟩ : Blk π (Quotient.mk π a)) n
      simp only at this
      rw [this, hn]
  · intro g hg
    have hg' := (mem_filter.1 hg).2
    rw [Fintype.mem_piFinset]
    intro P
    refine mem_filter.2 ⟨mem_univ _, fun x y => ?_⟩
    rw [restrict, sameCycle_subtypePerm]
    change (SameCycle.setoid g).r x.1 y.1
    rw [hg']
    exact Quotient.exact (x.2.trans y.2.symm)
  · intro F _
    funext P
    ext x
    simp only [restrict, subtypePerm_apply]
    exact assemble_apply_val π F x
  · intro g _
    ext a
    exact assemble_apply_val π _ (⟨a, rfl⟩ : Blk π (Quotient.mk π a))
  · intro F _
    rw [sign_assemble, Units.coe_prod]

/-- The Möbius function as a signed count of permutations. -/
theorem moebius_eq :
    moebius π = ∑ g ∈ univ.filter (fun g : Perm A => SameCycle.setoid g = π), (sign g : ℤ) := by
  rw [sum_sign_orbit]
  have hne : ∀ P : Quotient π, 1 ≤ Fintype.card (Blk π P) := by
    intro P
    induction P using Quotient.inductionOn with
    | h a => exact Fintype.card_pos_iff.2 ⟨⟨a, rfl⟩⟩
  rw [Finset.prod_congr rfl fun P _ => sum_sign_full (hne P)]
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, moebius, finprod_eq_prod_of_fintype]
  congr 1
  · congr 1
    have hcard : Fintype.card A = ∑ P : Quotient π, Fintype.card (Blk π P) := by
      rw [← Fintype.card_sigma]
      exact (Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk π))).symm
    have h2 : ∑ P : Quotient π, (Fintype.card (Blk π P) - 1) + Fintype.card (Quotient π) =
        ∑ P : Quotient π, Fintype.card (Blk π P) := by
      rw [Fintype.card, Finset.card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun P _ => Nat.sub_add_cancel (hne P)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    omega
  · refine prod_congr rfl fun P _ => ?_
    rw [Nat.card_eq_fintype_card]

/-- Maps invariant under `g` are the maps factoring through the orbits of `g`. -/
theorem sum_fix_eq {I M : Type} [Fintype I] [AddCommGroup M] (g : Perm A) (p : (A → I) → M) :
    ∑ h ∈ univ.filter (fun h : A → I => h ∘ g = h), p h =
      ∑ᶠ h : Quotient (SameCycle.setoid g) → I, p (h ∘ Quotient.mk _) := by
  let : Fintype (Quotient (SameCycle.setoid g)) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  symm
  refine Finset.sum_bij (fun h _ => h ∘ Quotient.mk _) ?_ ?_ ?_ ?_
  · intro h _
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    funext a
    simp only [Function.comp_apply]
    congr 1
    exact Quotient.sound (sameCycle_apply_left.2 (SameCycle.refl _ _))
  · intro h₁ _ h₂ _ hh
    funext q
    induction q using Quotient.inductionOn with
    | h a => exact congrFun hh a
  · intro h hh
    exact ⟨Quotient.lift h fun a b hab => sameCycle_eq h g (mem_filter.1 hh).2 hab,
      mem_univ _, rfl⟩
  · intro _ _; rfl

end decomp

/--
---
conclusion: Lax382186.PartitionInversion.sum_injective_eq
---
Write `μ_π` as the signed count of permutations whose cycles are the blocks of `π`
(one full cycle, `(|P|-1)!` choices of sign `(-1)^(|P|-1)`, per block); then the right-hand
side is `∑_h p_h ∑_{g : h ∘ g = h} sign g`, and the inner sum is `[h injective]` by the
sign-reversing involution `g ↦ (a b) g` for any `a ≠ b` with `h a = h b`.
-/
theorem sum_injective_eq {A I M : Type} [Finite A] [Finite I] [AddCommGroup M]
    (p : (A → I) → M) :
    ∑ᶠ (h : A → I) (_ : Function.Injective h), p h =
      ∑ᶠ π : Setoid A, moebius π • ∑ᶠ h : Quotient π → I, p (h ∘ Quotient.mk π) := by
  let := Fintype.ofFinite A
  let := Fintype.ofFinite I
  have := finite_setoid A
  let := Fintype.ofFinite (Setoid A)
  conv_lhs => rw [finsum_eq_sum_of_fintype]
  conv_rhs => rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_if]
  have step1 : ∀ h : A → I, (if Function.Injective h then p h else 0) =
      (∑ g ∈ univ.filter (fun g : Perm A => h ∘ g = h), (sign g : ℤ)) • p h := by
    intro h; rw [sum_sign_fix]; split_ifs <;> simp
  simp_rw [step1, Finset.sum_smul]
  have step2 : ∑ h : A → I, ∑ g ∈ univ.filter (fun g : Perm A => h ∘ g = h),
      (sign g : ℤ) • p h =
      ∑ g : Perm A, (sign g : ℤ) • ∑ h ∈ univ.filter (fun h : A → I => h ∘ g = h), p h := by
    simp_rw [Finset.sum_filter, Finset.smul_sum, smul_ite, smul_zero]
    exact Finset.sum_comm
  rw [step2]
  simp_rw [sum_fix_eq]
  rw [← Finset.sum_fiberwise univ (fun g : Perm A => SameCycle.setoid g)]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [moebius_eq, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g hg => ?_
  have := (mem_filter.1 hg).2
  subst this
  rfl

end Lax382186Proofs.PartitionInversion
