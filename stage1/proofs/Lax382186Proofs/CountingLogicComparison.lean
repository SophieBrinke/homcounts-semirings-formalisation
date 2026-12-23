import Lax382186.CountingLogicComparison
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic

/-!
# Counting logic versus `FO` with `ℕ`-semantics (Proposition 2.3)

We fix a bound `N` on the number of vertices and consider the class of
`{0,1}`-annotated `ℕ`-graphs with at most `N` vertices (`Good N`).

* `FO ⇒ C`: every `FO` formula `ψ` has, for every `m`, a counting-logic formula
  expressing `π⟦ψ⟧ = m`, with no more variables, no more free variables and
  no larger quantifier rank (`ndef_eval`).
* `C ⇒ FO`: the indicator of every counting-logic formula `φ` is, on `Good N`
  graphs, a rational affine combination of values of `FO` formulas with no
  more variables, free variables and quantifier rank (`rep_holds`); the
  counting quantifier is handled by Lagrange interpolation, using that counts
  are bounded by `N`.
-/

namespace Lax382186Proofs.CountingLogicComparison

open Lax382186.SGraphs Lax382186.CountingLogic Lax382186.FirstOrderLogic

/-- The graphs under consideration: `{0,1}`-annotated with at most `N` vertices. -/
def Good (N : ℕ) (K : SGraph ℕ) : Prop :=
  (∀ u v, K.π u v ≤ 1) ∧ Nat.card K.V ≤ N

/-! ## Counting helpers -/

theorem natCard_subtype_eq_card_filter {V : Type} [Fintype V] (p : V → Prop)
    [DecidablePred p] : Nat.card {v // p v} = (Finset.univ.filter p).card := by
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem sum_range_ite_lt (x : ℕ) : ∀ M : ℕ,
    (∑ t ∈ Finset.range M, if t < x then 1 else 0) = min M x
  | 0 => by simp
  | M + 1 => by
    rw [Finset.sum_range_succ, sum_range_ite_lt x M]
    split_ifs <;> omega

/-- Layer-cake formula for a bounded function. -/
theorem sum_eq_sum_layers {V : Type} [Fintype V] (f : V → ℕ) (M : ℕ)
    (hM : ∀ v, f v ≤ M) :
    ∑ v, f v = ∑ t ∈ Finset.range M, (Finset.univ.filter fun v => t + 1 ≤ f v).card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := sum_range_ite_lt (f v) M
  have h2 : (∑ t ∈ Finset.range M, if t + 1 ≤ f v then 1 else 0)
      = ∑ t ∈ Finset.range M, if t < f v then 1 else 0 :=
    Finset.sum_congr rfl fun t _ => by simp only [Nat.succ_le_iff]
  rw [h2, this]
  have := hM v
  omega

theorem sum_eq_iff_layers {V : Type} [Fintype V] (f : V → ℕ) (m : ℕ) :
    ∑ v, f v = m ↔
      (Finset.univ.filter fun v => m + 1 ≤ f v).card = 0 ∧
      ∑ t ∈ Finset.range m, (Finset.univ.filter fun v => t + 1 ≤ f v).card = m := by
  constructor
  · intro h
    have hle : ∀ v, f v ≤ m := fun v => h ▸
      Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
    refine ⟨?_, ?_⟩
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro v _
      have := hle v
      omega
    · rw [← sum_eq_sum_layers f m hle, h]
  · rintro ⟨h0, h1⟩
    have hle : ∀ v, f v ≤ m := by
      intro v
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h0
      have := h0 (Finset.mem_univ v)
      omega
    rw [sum_eq_sum_layers f m hle, h1]

theorem prod_eq_prod_fibers {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ)
    (S : Finset ℕ) (hS : ∀ v, f v ∈ S) :
    ∏ v, f v = ∏ t ∈ S, t ^ (Finset.univ.filter fun v => f v = t).card := by
  rw [← Finset.prod_fiberwise_of_maps_to (s := Finset.univ) (t := S) (g := f)
    (fun v _ => hS v)]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => t) (fun v hv => (Finset.mem_filter.mp hv).2),
    Finset.prod_const]

theorem prod_eq_iff_fibers {V : Type} [Fintype V] [DecidableEq V] (f : V → ℕ) (m : ℕ)
    (hm : 1 ≤ m) :
    ∏ v, f v = m ↔ (∀ v, ∃ t ∈ Finset.Icc 1 m, f v = t) ∧
      ∏ t ∈ Finset.Icc 1 m, t ^ (Finset.univ.filter fun v => f v = t).card = m := by
  constructor
  · intro h
    have hS : ∀ v, f v ∈ Finset.Icc 1 m := by
      intro v
      have hd : f v ∣ m := h ▸ Finset.dvd_prod_of_mem f (Finset.mem_univ v)
      have hpos : 0 < f v := Nat.pos_of_ne_zero fun h0 => by
        rw [h0, zero_dvd_iff] at hd; omega
      exact Finset.mem_Icc.mpr ⟨hpos, Nat.le_of_dvd (by omega) hd⟩
    exact ⟨fun v => ⟨f v, hS v, rfl⟩, by rw [← prod_eq_prod_fibers f _ hS, h]⟩
  · rintro ⟨h0, h1⟩
    have hS : ∀ v, f v ∈ Finset.Icc 1 m := by
      intro v
      obtain ⟨t, ht, e⟩ := h0 v
      exact e ▸ ht
    rw [prod_eq_prod_fibers f _ hS, h1]

/-! ## `FO ⇒ C`: definability of `FO` values in counting logic -/

/-- `P` is defined on `Good N` graphs by a counting-logic formula with
variables in `X`, free variables in `Y` and quantifier rank at most `r`. -/
def PDef (N : ℕ) (X Y : Finset ℕ) (r : ℕ)
    (P : (K : SGraph ℕ) → (ℕ → K.V) → Prop) : Prop :=
  ∃ D : CFormula, D.vars ⊆ X ∧ D.freeVars ⊆ Y ∧ D.qr ≤ r ∧
    ∀ K, Good N K → ∀ a, D.Holds K a ↔ P K a

/-- Every level set of the `ℕ`-valued function `F` is `PDef`. -/
def NDef (N : ℕ) (X Y : Finset ℕ) (r : ℕ)
    (F : (K : SGraph ℕ) → (ℕ → K.V) → ℕ) : Prop :=
  ∀ m, PDef N X Y r (fun K a => F K a = m)

section PDefLemmas

variable {N : ℕ} {X Y : Finset ℕ} {r : ℕ}

theorem PDef.mono {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P)
    {X' Y' : Finset ℕ} {r' : ℕ} (hX : X ⊆ X') (hY : Y ⊆ Y') (hr : r ≤ r') :
    PDef N X' Y' r' P := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  exact ⟨D, h1.trans hX, h2.trans hY, h3.trans hr, h4⟩

theorem PDef.congr {P Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P)
    (hPQ : ∀ K, Good N K → ∀ a, P K a ↔ Q K a) : PDef N X Y r Q := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  exact ⟨D, h1, h2, h3, fun K hK a => (h4 K hK a).trans (hPQ K hK a)⟩

theorem PDef.not {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) :
    PDef N X Y r (fun K a => ¬ P K a) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  exact ⟨D.not, h1, h2, h3, fun K hK a => not_congr (h4 K hK a)⟩

theorem PDef.and {P Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (hP : PDef N X Y r P)
    (hQ : PDef N X Y r Q) : PDef N X Y r (fun K a => P K a ∧ Q K a) := by
  obtain ⟨D, h1, h2, h3, h4⟩ := hP
  obtain ⟨E, e1, e2, e3, e4⟩ := hQ
  refine ⟨D.and E, ?_, ?_, ?_, fun K hK a => and_congr (h4 K hK a) (e4 K hK a)⟩
  · exact Finset.union_subset h1 e1
  · exact Finset.union_subset h2 e2
  · exact max_le h3 e3

theorem PDef.or {P Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (hP : PDef N X Y r P)
    (hQ : PDef N X Y r Q) : PDef N X Y r (fun K a => P K a ∨ Q K a) :=
  (hP.not.and hQ.not).not.congr fun _ _ _ => by tauto

theorem PDef.false_of {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) :
    PDef N X Y r (fun _ _ => False) :=
  (h.and h.not).congr fun _ _ _ => by tauto

theorem PDef.true_of {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) :
    PDef N X Y r (fun _ _ => True) :=
  h.false_of.not.congr fun _ _ _ => by tauto

theorem PDef.exists_finset {ι : Type} (s : Finset ι)
    {P : ι → (K : SGraph ℕ) → (ℕ → K.V) → Prop} {Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop}
    (hQ : PDef N X Y r Q) (h : ∀ j ∈ s, PDef N X Y r (P j)) :
    PDef N X Y r (fun K a => ∃ j ∈ s, P j K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact hQ.false_of.congr fun _ _ _ => by simp
  | insert j s hj ih =>
    have := (h j (Finset.mem_insert_self _ _)).or
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))
    exact this.congr fun _ _ _ => by simp

/-- Counting the witnesses of a definable property for the variable `xᵢ`. -/
theorem PDef.count {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) (i : ℕ) :
    NDef N (insert i X) (Y.erase i) (r + 1)
      (fun K a => Nat.card {v : K.V // P K (Function.update a i v)}) := by
  intro m
  obtain ⟨D, h1, h2, h3, h4⟩ := h
  refine ⟨(CFormula.exGe m i D).and (CFormula.exGe (m + 1) i D).not, ?_, ?_, ?_, ?_⟩
  · exact Finset.union_subset (Finset.insert_subset_insert _ h1)
      (Finset.insert_subset_insert _ h1)
  · exact Finset.union_subset (Finset.erase_subset_erase _ h2)
      (Finset.erase_subset_erase _ h2)
  · show max (D.qr + 1) (D.qr + 1) ≤ r + 1
    omega
  · intro K hK a
    show m ≤ Nat.card {v : K.V // D.Holds K (Function.update a i v)} ∧
      ¬ (m + 1 ≤ Nat.card {v : K.V // D.Holds K (Function.update a i v)}) ↔ _
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun v => h4 K hK (Function.update a i v))]
    beta_reduce
    omega

theorem PDef.exists_v {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) (i : ℕ) :
    PDef N (insert i X) (Y.erase i) (r + 1)
      (fun K a => ∃ v, P K (Function.update a i v)) := by
  refine (h.count i 0).not.congr fun K _ a => ?_
  beta_reduce
  have := Fintype.ofFinite K.V
  classical
  rw [natCard_subtype_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

theorem PDef.forall_v {P : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (h : PDef N X Y r P) (i : ℕ) :
    PDef N (insert i X) (Y.erase i) (r + 1)
      (fun K a => ∀ v, P K (Function.update a i v)) :=
  (h.not.exists_v i).not.congr fun _ _ _ => by simp

theorem NDef.mono {F : (K : SGraph ℕ) → (ℕ → K.V) → ℕ} (h : NDef N X Y r F)
    {X' Y' : Finset ℕ} {r' : ℕ} (hX : X ⊆ X') (hY : Y ⊆ Y') (hr : r ≤ r') :
    NDef N X' Y' r' F := fun m => (h m).mono hX hY hr

theorem NDef.congr {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℕ} (h : NDef N X Y r F)
    (hFG : ∀ K, Good N K → ∀ a, F K a = G K a) : NDef N X Y r G := fun m =>
  (h m).congr fun K hK a => by rw [hFG K hK a]

theorem NDef.const_of {Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (hQ : PDef N X Y r Q)
    (c : ℕ) : NDef N X Y r (fun _ _ => c) := by
  intro m
  by_cases hm : c = m
  · exact hQ.true_of.congr fun _ _ _ => by simp [hm]
  · exact hQ.false_of.congr fun _ _ _ => by simp [hm]

theorem NDef.add {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℕ} (hF : NDef N X Y r F)
    (hG : NDef N X Y r G) : NDef N X Y r (fun K a => F K a + G K a) := by
  intro m
  refine (PDef.exists_finset (Finset.range (m + 1)) (hF 0)
    (P := fun j K a => F K a = j ∧ G K a = m - j)
    (fun j _ => (hF j).and (hG (m - j)))).congr fun K _ a => ?_
  simp only [Finset.mem_range]
  constructor
  · rintro ⟨j, hj, h1, h2⟩
    omega
  · intro h
    exact ⟨F K a, by omega, rfl, by omega⟩

theorem NDef.mul {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℕ} (hF : NDef N X Y r F)
    (hG : NDef N X Y r G) : NDef N X Y r (fun K a => F K a * G K a) := by
  intro m
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ((hF 0).or (hG 0)).congr fun _ _ _ => mul_eq_zero.symm
  refine (PDef.exists_finset
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter fun p => p.1 * p.2 = m) (hF 0)
    (P := fun p K a => F K a = p.1 ∧ G K a = p.2)
    (fun p _ => (hF p.1).and (hG p.2))).congr fun K _ a => ?_
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨p, ⟨-, hp⟩, h1, h2⟩
    rw [h1, h2, hp]
  · intro h
    have hF0 : 0 < F K a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_mul] at h; omega
    have hG0 : 0 < G K a := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero] at h; omega
    refine ⟨(F K a, G K a), ⟨⟨?_, ?_⟩, h⟩, rfl, rfl⟩
    · have := Nat.le_mul_of_pos_right (F K a) hG0
      omega
    · have := Nat.le_mul_of_pos_left (G K a) hF0
      omega

theorem NDef.comp {F : (K : SGraph ℕ) → (ℕ → K.V) → ℕ} (hF : NDef N X Y r F)
    (f : ℕ → ℕ) (B : ℕ → ℕ) (hB : ∀ c m, f c = m → c < B m) :
    NDef N X Y r (fun K a => f (F K a)) := by
  intro m
  refine (PDef.exists_finset ((Finset.range (B m)).filter fun c => f c = m) (hF 0)
    (P := fun c K a => F K a = c) fun c _ => hF c).congr fun K _ a => ?_
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨c, ⟨-, hc⟩, h⟩
    rw [h, hc]
  · intro h
    exact ⟨F K a, ⟨hB _ _ h, h⟩, rfl⟩

theorem NDef.sum {ι : Type} (s : Finset ι) {F : ι → (K : SGraph ℕ) → (ℕ → K.V) → ℕ}
    {Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (hQ : PDef N X Y r Q)
    (h : ∀ j ∈ s, NDef N X Y r (F j)) :
    NDef N X Y r (fun K a => ∑ j ∈ s, F j K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (NDef.const_of hQ 0).congr fun _ _ _ => by simp
  | insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr
      fun _ _ _ => by rw [Finset.sum_insert hj]

theorem NDef.prod {ι : Type} (s : Finset ι) {F : ι → (K : SGraph ℕ) → (ℕ → K.V) → ℕ}
    {Q : (K : SGraph ℕ) → (ℕ → K.V) → Prop} (hQ : PDef N X Y r Q)
    (h : ∀ j ∈ s, NDef N X Y r (F j)) :
    NDef N X Y r (fun K a => ∏ j ∈ s, F j K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (NDef.const_of hQ 1).congr fun _ _ _ => by simp
  | insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr
      fun _ _ _ => by rw [Finset.prod_insert hj]

end PDefLemmas

theorem eval_ex {K : SGraph ℕ} [Fintype K.V] (i : ℕ) (ψ : Formula) (a : ℕ → K.V) :
    (Formula.ex i ψ).eval K a = ∑ v, ψ.eval K (Function.update a i v) := by
  show ∑ᶠ v : K.V, ψ.eval K (Function.update a i v) = _
  rw [finsum_eq_sum_of_fintype]

theorem eval_all {K : SGraph ℕ} [Fintype K.V] (i : ℕ) (ψ : Formula) (a : ℕ → K.V) :
    (Formula.all i ψ).eval K a = ∏ v, ψ.eval K (Function.update a i v) := by
  show ∏ᶠ v : K.V, ψ.eval K (Function.update a i v) = _
  rw [finprod_eq_prod_of_fintype]

/-- Every `FO` value is definable in counting logic with no more variables,
free variables or quantifier rank. -/
theorem ndef_eval (N : ℕ) :
    ∀ ψ : Formula, NDef N ψ.vars ψ.freeVars ψ.qr (fun K a => ψ.eval K a)
  | .rel i j => by
    intro m
    have base : PDef N {i, j} {i, j} 0 (fun K a => K.π (a i) (a j) ≠ 0) :=
      ⟨.rel i j, subset_rfl, subset_rfl, le_rfl, fun _ _ _ => Iff.rfl⟩
    rcases m with _ | _ | m
    · exact base.not.congr fun K _ a => by
        show ¬¬K.π (a i) (a j) = 0 ↔ K.π (a i) (a j) = 0
        tauto
    · exact base.congr fun K hK a => by
        have := hK.1 (a i) (a j)
        show K.π (a i) (a j) ≠ 0 ↔ K.π (a i) (a j) = 0 + 1
        omega
    · exact base.false_of.congr fun K hK a => by
        have := hK.1 (a i) (a j)
        show False ↔ K.π (a i) (a j) = m + 1 + 1
        exact ⟨False.elim, fun h => by omega⟩
  | .eq i j => by
    intro m
    have base : PDef N {i, j} {i, j} 0 (fun K a => a i = a j) :=
      ⟨.eq i j, subset_rfl, subset_rfl, le_rfl, fun _ _ _ => Iff.rfl⟩
    rcases m with _ | _ | m
    · exact base.not.congr fun K _ a => by simp [Formula.eval]
    · exact base.congr fun K _ a => by simp [Formula.eval]
    · exact base.false_of.congr fun K _ a => by
        show False ↔ Formula.eval K (Formula.eq i j) a = m + 1 + 1
        simp only [Formula.eval]
        split_ifs <;> simp
  | .ne i j => by
    intro m
    have base : PDef N {i, j} {i, j} 0 (fun K a => a i = a j) :=
      ⟨.eq i j, subset_rfl, subset_rfl, le_rfl, fun _ _ _ => Iff.rfl⟩
    rcases m with _ | _ | m
    · exact base.congr fun K _ a => by simp [Formula.eval]
    · exact base.not.congr fun K _ a => by simp [Formula.eval]
    · exact base.false_of.congr fun K _ a => by
        show False ↔ Formula.eval K (Formula.ne i j) a = m + 1 + 1
        simp only [Formula.eval]
        split_ifs <;> simp
  | .and ψ θ => by
    have h1 := (ndef_eval N ψ).mono (X' := ψ.vars ∪ θ.vars) (Y' := ψ.freeVars ∪ θ.freeVars)
      (r' := max ψ.qr θ.qr) Finset.subset_union_left Finset.subset_union_left (le_max_left _ _)
    have h2 := (ndef_eval N θ).mono (X' := ψ.vars ∪ θ.vars) (Y' := ψ.freeVars ∪ θ.freeVars)
      (r' := max ψ.qr θ.qr) Finset.subset_union_right Finset.subset_union_right
      (le_max_right _ _)
    exact (h1.mul h2).congr fun _ _ _ => rfl
  | .or ψ θ => by
    have h1 := (ndef_eval N ψ).mono (X' := ψ.vars ∪ θ.vars) (Y' := ψ.freeVars ∪ θ.freeVars)
      (r' := max ψ.qr θ.qr) Finset.subset_union_left Finset.subset_union_left (le_max_left _ _)
    have h2 := (ndef_eval N θ).mono (X' := ψ.vars ∪ θ.vars) (Y' := ψ.freeVars ∪ θ.freeVars)
      (r' := max ψ.qr θ.qr) Finset.subset_union_right Finset.subset_union_right
      (le_max_right _ _)
    exact (h1.add h2).congr fun _ _ _ => rfl
  | .ex i θ => by
    have hF := ndef_eval N θ
    -- `t ≤ F`
    have hGe : ∀ t, PDef N θ.vars θ.freeVars θ.qr (fun K a => t ≤ θ.eval K a) := fun t =>
      (PDef.exists_finset (Finset.range t) (hF 0) (P := fun s K a => θ.eval K a = s)
        fun s _ => hF s).not.congr fun K _ a => by
          simp only [Finset.mem_range]
          constructor
          · intro h; by_contra h'; exact h ⟨_, by omega, rfl⟩
          · rintro h ⟨s, hs, e⟩; omega
    have hCnt := fun t => (hGe t).count i
    intro m
    refine ((hCnt (m + 1) 0).and (NDef.sum (Finset.range m) (hCnt 0 0)
      (F := fun t K a => Nat.card {v : K.V // t + 1 ≤ θ.eval K (Function.update a i v)})
      (fun t _ => hCnt (t + 1)) m)).congr fun K _ a => ?_
    have := Fintype.ofFinite K.V
    classical
    simp only [natCard_subtype_eq_card_filter]
    show _ ↔ (Formula.ex i θ).eval K a = m
    rw [eval_ex, sum_eq_iff_layers]
  | .all i θ => by
    have hF := ndef_eval N θ
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · refine ((hF 0).exists_v i).congr fun K _ a => ?_
      have := Fintype.ofFinite K.V
      show _ ↔ (Formula.all i θ).eval K a = 0
      rw [eval_all, Finset.prod_eq_zero_iff]
      simp
    have hIn : PDef N (insert i θ.vars) (θ.freeVars.erase i) (θ.qr + 1)
        (fun K a => ∀ v, ∃ t ∈ Finset.Icc 1 m, θ.eval K (Function.update a i v) = t) :=
      (PDef.exists_finset (Finset.Icc 1 m) (hF 0) (P := fun t K a => θ.eval K a = t)
        fun t _ => hF t).forall_v i
    have hPow : ∀ t ∈ Finset.Icc 1 m, NDef N (insert i θ.vars) (θ.freeVars.erase i)
        (θ.qr + 1)
        (fun K a => t ^ Nat.card {v : K.V // θ.eval K (Function.update a i v) = t}) := by
      intro t ht
      rcases (Finset.mem_Icc.mp ht).1.eq_or_lt with rfl | ht2
      · exact (NDef.const_of hIn 1).congr fun _ _ _ => by simp
      · exact ((hF t).count i).comp (fun c => t ^ c) (fun m' => m' + 1) fun c m' hc => by
          have := Nat.lt_pow_self (n := c) ht2
          omega
    refine (hIn.and (NDef.prod (Finset.Icc 1 m) hIn hPow m)).congr fun K _ a => ?_
    have := Fintype.ofFinite K.V
    classical
    simp only [natCard_subtype_eq_card_filter]
    show _ ↔ (Formula.all i θ).eval K a = m
    rw [eval_all, prod_eq_iff_fibers _ _ hm]

/-! ## `C ⇒ FO`: indicators of counting-logic formulas as affine combinations -/

/-- On `Good N` graphs, `F` is a rational affine combination of values of `FO`
formulas with variables in `X`, free variables in `Y` and quantifier rank at
most `r`. -/
def Rep (N : ℕ) (X Y : Finset ℕ) (r : ℕ) (F : (K : SGraph ℕ) → (ℕ → K.V) → ℚ) : Prop :=
  ∃ (c₀ : ℚ) (ι : Type) (_ : Fintype ι) (c : ι → ℚ) (ψ : ι → Formula),
    (∀ j, (ψ j).vars ⊆ X ∧ (ψ j).freeVars ⊆ Y ∧ (ψ j).qr ≤ r) ∧
    ∀ K, Good N K → ∀ a, F K a = c₀ + ∑ j, c j * (((ψ j).eval K a : ℕ) : ℚ)

section RepLemmas

variable {N : ℕ} {X Y : Finset ℕ} {r : ℕ}

theorem Rep.mono {F : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (h : Rep N X Y r F)
    {X' Y' : Finset ℕ} {r' : ℕ} (hX : X ⊆ X') (hY : Y ⊆ Y') (hr : r ≤ r') :
    Rep N X' Y' r' F := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, h⟩ := h
  exact ⟨c₀, ι, inferInstance, c, ψ, fun j => ⟨(hψ j).1.trans hX, (hψ j).2.1.trans hY,
    (hψ j).2.2.trans hr⟩, h⟩

theorem Rep.congr {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (h : Rep N X Y r F)
    (hFG : ∀ K, Good N K → ∀ a, F K a = G K a) : Rep N X Y r G := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, h⟩ := h
  exact ⟨c₀, ι, inferInstance, c, ψ, hψ, fun K hK a => (hFG K hK a) ▸ h K hK a⟩

theorem Rep.const (c : ℚ) : Rep N X Y r (fun _ _ => c) :=
  ⟨c, Empty, inferInstance, Empty.elim, Empty.elim, fun j => j.elim, fun _ _ _ => by simp⟩

theorem Rep.atom (ψ : Formula) : Rep N ψ.vars ψ.freeVars ψ.qr
    (fun K a => ((ψ.eval K a : ℕ) : ℚ)) :=
  ⟨0, Unit, inferInstance, fun _ => 1, fun _ => ψ,
    fun _ => ⟨subset_rfl, subset_rfl, le_rfl⟩, fun _ _ _ => by simp⟩

theorem Rep.add {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (hF : Rep N X Y r F)
    (hG : Rep N X Y r G) : Rep N X Y r (fun K a => F K a + G K a) := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, hF⟩ := hF
  obtain ⟨d₀, κ, _, d, θ, hθ, hG⟩ := hG
  refine ⟨c₀ + d₀, ι ⊕ κ, inferInstance, Sum.elim c d, Sum.elim ψ θ, ?_, ?_⟩
  · rintro (j | j)
    · exact hψ j
    · exact hθ j
  · intro K hK a
    beta_reduce
    rw [hF K hK a, hG K hK a, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    ring

theorem Rep.smul {F : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (hF : Rep N X Y r F) (e : ℚ) :
    Rep N X Y r (fun K a => e * F K a) := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, hF⟩ := hF
  refine ⟨e * c₀, ι, inferInstance, fun j => e * c j, ψ, hψ, fun K hK a => ?_⟩
  beta_reduce
  rw [hF K hK a, mul_add, Finset.mul_sum]
  simp only [mul_assoc]

theorem Rep.mul {F G : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (hF : Rep N X Y r F)
    (hG : Rep N X Y r G) : Rep N X Y r (fun K a => F K a * G K a) := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, hF⟩ := hF
  obtain ⟨d₀, κ, _, d, θ, hθ, hG⟩ := hG
  refine ⟨c₀ * d₀, ι ⊕ κ ⊕ (ι × κ), inferInstance,
    Sum.elim (fun j => c j * d₀) (Sum.elim (fun l => c₀ * d l) (fun p => c p.1 * d p.2)),
    Sum.elim ψ (Sum.elim θ (fun p => (ψ p.1).and (θ p.2))), ?_, ?_⟩
  · rintro (j | l | ⟨j, l⟩)
    · exact hψ j
    · exact hθ l
    · exact ⟨Finset.union_subset (hψ j).1 (hθ l).1,
        Finset.union_subset (hψ j).2.1 (hθ l).2.1, max_le (hψ j).2.2 (hθ l).2.2⟩
  · intro K hK a
    beta_reduce
    rw [hF K hK a, hG K hK a, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have e1 : (∑ j, c j * (((ψ j).eval K a : ℕ) : ℚ)) * d₀ = ∑ j, c j * d₀ * (((ψ j).eval K a : ℕ) : ℚ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e2 : c₀ * (∑ l, d l * (((θ l).eval K a : ℕ) : ℚ)) = ∑ l, c₀ * d l * (((θ l).eval K a : ℕ) : ℚ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    have e3 : (∑ j, c j * (((ψ j).eval K a : ℕ) : ℚ)) * (∑ l, d l * (((θ l).eval K a : ℕ) : ℚ)) =
        ∑ j, ∑ l, c j * d l * ((((ψ j).and (θ l)).eval K a : ℕ) : ℚ) := by
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      show _ = c j * d l * (((ψ j).eval K a * (θ l).eval K a : ℕ) : ℚ)
      push_cast
      ring
    rw [← e1, ← e2, ← e3]
    ring

theorem Rep.sum {ι : Type} (s : Finset ι) {F : ι → (K : SGraph ℕ) → (ℕ → K.V) → ℚ}
    (h : ∀ j ∈ s, Rep N X Y r (F j)) : Rep N X Y r (fun K a => ∑ j ∈ s, F j K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Rep.const 0).congr fun _ _ _ => by simp
  | insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).add
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr
      fun _ _ _ => by rw [Finset.sum_insert hj]

theorem Rep.prod {ι : Type} (s : Finset ι) {F : ι → (K : SGraph ℕ) → (ℕ → K.V) → ℚ}
    (h : ∀ j ∈ s, Rep N X Y r (F j)) : Rep N X Y r (fun K a => ∏ j ∈ s, F j K a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Rep.const 1).congr fun _ _ _ => by simp
  | insert j s hj ih =>
    exact ((h j (Finset.mem_insert_self _ _)).mul
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).congr
      fun _ _ _ => by rw [Finset.prod_insert hj]

/-- Summing over the values of the variable `xᵢ`. -/
theorem Rep.quant {F : (K : SGraph ℕ) → (ℕ → K.V) → ℚ} (hF : Rep N X Y r F) (i : ℕ) :
    Rep N (insert i X) (Y.erase i) (r + 1)
      (fun K a => ∑ᶠ v : K.V, F K (Function.update a i v)) := by
  obtain ⟨c₀, ι, _, c, ψ, hψ, hF⟩ := hF
  refine ⟨0, Option ι, inferInstance, Option.elim' c₀ c,
    Option.elim' (Formula.ex i (Formula.eq i i)) fun j => Formula.ex i (ψ j), ?_, ?_⟩
  · rintro (_ | j)
    · refine ⟨?_, ?_, ?_⟩
      · show insert i ({i, i} : Finset ℕ) ⊆ _
        simp
      · show ({i, i} : Finset ℕ).erase i ⊆ _
        simp
      · show 0 + 1 ≤ r + 1
        omega
    · exact ⟨Finset.insert_subset_insert _ (hψ j).1, Finset.erase_subset_erase _ (hψ j).2.1,
        Nat.succ_le_succ (hψ j).2.2⟩
  · intro K hK a
    have := Fintype.ofFinite K.V
    beta_reduce
    rw [finsum_eq_sum_of_fintype, Fintype.sum_option]
    simp only [Option.elim', eval_ex, Nat.cast_sum]
    simp_rw [hF K hK]
    rw [Finset.sum_add_distrib, Finset.sum_comm, zero_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      simp [Formula.eval]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]

end RepLemmas

/-- Lagrange interpolation of the threshold `n ≤ x` on `{0, …, N}`. -/
theorem threshold_interp (N n x : ℕ) (hx : x ≤ N) [Decidable (n ≤ x)] :
    (if n ≤ x then (1 : ℚ) else 0) =
      ∑ t ∈ (Finset.range (N + 1)).filter (fun t => n ≤ t),
        ∏ s ∈ (Finset.range (N + 1)).erase t, ((x : ℚ) - s) / ((t : ℚ) - s) := by
  have key : ∀ t, (∏ s ∈ (Finset.range (N + 1)).erase t, ((x : ℚ) - s) / ((t : ℚ) - s)) =
      if x = t then 1 else 0 := by
    intro t
    split_ifs with h
    · subst h
      refine Finset.prod_eq_one fun s hs => div_self ?_
      rw [sub_ne_zero, Ne, Nat.cast_inj]
      exact fun e => (Finset.mem_erase.mp hs).1 e.symm
    · refine Finset.prod_eq_zero (i := x) (Finset.mem_erase.mpr ⟨h, ?_⟩) (by simp)
      exact Finset.mem_range.mpr (by omega)
  simp_rw [key]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_filter, Finset.mem_range]
  split_ifs <;> first | rfl | omega

open Classical in
/-- The indicator of every counting-logic formula is an affine combination of
`FO` values with no more variables, free variables or quantifier rank. -/
theorem rep_holds (N : ℕ) :
    ∀ φ : CFormula, Rep N φ.vars φ.freeVars φ.qr
      (fun K a => if φ.Holds K a then (1 : ℚ) else 0)
  | .rel i j => (Rep.atom (Formula.rel i j)).congr fun K hK a => by
      have := hK.1 (a i) (a j)
      have hh : CFormula.Holds K (.rel i j) a ↔ K.π (a i) (a j) ≠ 0 := Iff.rfl
      have he : Formula.eval K (Formula.rel i j) a = K.π (a i) (a j) := rfl
      simp only [hh, he]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h | h <;> simp [h]
  | .eq i j => (Rep.atom (Formula.eq i j)).congr fun K _ a => by
      show (((if a i = a j then 1 else 0 : ℕ)) : ℚ) = if a i = a j then 1 else 0
      split_ifs <;> simp
  | .not φ => ((Rep.const 1).add ((rep_holds N φ).smul (-1))).congr fun K _ a => by
      have hh : CFormula.Holds K φ.not a ↔ ¬ φ.Holds K a := Iff.rfl
      simp only [hh]
      split_ifs <;> norm_num
  | .and φ ψ => by
    have h1 := (rep_holds N φ).mono (X' := φ.vars ∪ ψ.vars) (Y' := φ.freeVars ∪ ψ.freeVars)
      (r' := max φ.qr ψ.qr) Finset.subset_union_left Finset.subset_union_left (le_max_left _ _)
    have h2 := (rep_holds N ψ).mono (X' := φ.vars ∪ ψ.vars) (Y' := φ.freeVars ∪ ψ.freeVars)
      (r' := max φ.qr ψ.qr) Finset.subset_union_right Finset.subset_union_right
      (le_max_right _ _)
    exact (h1.mul h2).congr fun K _ a => by
      have hh : CFormula.Holds K (φ.and ψ) a ↔ φ.Holds K a ∧ ψ.Holds K a := Iff.rfl
      simp only [hh]
      split_ifs <;> simp_all
  | .exGe n i φ => by
    have hq := (rep_holds N φ).quant i
    refine (Rep.sum ((Finset.range (N + 1)).filter fun t => n ≤ t) fun t _ =>
      Rep.prod ((Finset.range (N + 1)).erase t) fun s _ =>
        ((hq.add (Rep.const (-(s : ℚ)))).smul (1 / ((t : ℚ) - s)))).congr fun K hK a => ?_
    have := Fintype.ofFinite K.V
    have hcnt : ∑ᶠ v : K.V, (if φ.Holds K (Function.update a i v) then (1 : ℚ) else 0) =
        (Nat.card {v : K.V // φ.Holds K (Function.update a i v)} : ℚ) := by
      rw [finsum_eq_sum_of_fintype, natCard_subtype_eq_card_filter, Finset.card_filter]
      push_cast
      rfl
    have hle : Nat.card {v : K.V // φ.Holds K (Function.update a i v)} ≤ N := by
      rw [natCard_subtype_eq_card_filter]
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      exact hK.2
    have hh : CFormula.Holds K (.exGe n i φ) a ↔
        n ≤ Nat.card {v : K.V // φ.Holds K (Function.update a i v)} := Iff.rfl
    simp only [hh]
    rw [threshold_interp N n _ hle, hcnt]
    refine Finset.sum_congr rfl fun t _ => Finset.prod_congr rfl fun s _ => ?_
    ring

/-! ## The equivalences -/

theorem good_of (G H : SGraph ℕ) (hG : ∀ u v, G.π u v ≤ 1) :
    Good (max (Nat.card G.V) (Nat.card H.V)) G :=
  ⟨hG, le_max_left _ _⟩

/-- Generic form for fragments given by a monotone bound on variables and
quantifier rank. -/
theorem equiv_generic (P : Finset ℕ → ℕ → Prop)
    (hP : ∀ X r X' r', P X r → X' ⊆ X → r' ≤ r → P X' r')
    (G H : SGraph ℕ) (hG : ∀ u v, G.π u v ≤ 1) (hH : ∀ u v, H.π u v ≤ 1) :
    CEquivalent (fun φ => P φ.vars φ.qr) G H ↔
      LogicallyEquivalent ℕ (fun φ => P φ.vars φ.qr) G H := by
  set N := max (Nat.card G.V) (Nat.card H.V)
  have gG : Good N G := good_of G H hG
  have gH : Good N H := ⟨hH, le_max_right _ _⟩
  constructor
  · intro hC ψ hψs hψP
    obtain ⟨D, h1, h2, h3, h4⟩ := ndef_eval N ψ (ψ.value G)
    have hDs : D.IsSentence := Finset.subset_empty.mp (hψs ▸ h2)
    have hDP : P D.vars D.qr := hP _ _ _ _ hψP h1 h3
    have hMG : D.Models G := (h4 G gG _).mpr rfl
    have hMH : D.Models H := (hC D hDs hDP).mp hMG
    exact ((h4 H gH _).mp hMH).symm
  · intro hL φ hφs hφP
    obtain ⟨c₀, ι, _, c, ψ, hψ, hrep⟩ := rep_holds N φ
    have eG := hrep G gG (fun _ => Classical.arbitrary G.V)
    have eH := hrep H gH (fun _ => Classical.arbitrary H.V)
    have hval : ∀ j, (ψ j).value G = (ψ j).value H := fun j =>
      hL (ψ j) (Finset.subset_empty.mp (hφs ▸ (hψ j).2.1))
        (hP _ _ _ _ hφP (hψ j).1 (hψ j).2.2)
    have hsum : (∑ j, c j * (((ψ j).eval G (fun _ => Classical.arbitrary G.V) : ℕ) : ℚ)) =
        ∑ j, c j * (((ψ j).eval H (fun _ => Classical.arbitrary H.V) : ℕ) : ℚ) :=
      Finset.sum_congr rfl fun j _ => by
        have := hval j
        unfold Formula.value at this
        rw [this]
    rw [hsum, ← eH] at eG
    unfold CFormula.Models
    classical
    by_cases hg : φ.Holds G (fun _ => Classical.arbitrary G.V) <;>
      by_cases hh : φ.Holds H (fun _ => Classical.arbitrary H.V) <;>
      simp_all

/--
---
conclusion: Lax382186.CountingLogicComparison.counting_iff_nat
---
Each `FO` value is definable in counting logic by level sets (sums via
layer-cake counts, products via fibre counts), and each counting-logic
indicator is an affine combination of `FO` values on graphs with at most `N`
vertices (counting quantifiers via Lagrange interpolation); both translations
preserve variables, free variables and quantifier rank.
-/
theorem counting_iff_nat (G H : SGraph ℕ) (hG : ∀ u v, G.π u v ≤ 1)
    (hH : ∀ u v, H.π u v ≤ 1) :
    (∀ k : ℕ, CEquivalent (fun φ => φ.vars.card ≤ k) G H ↔
      LogicallyEquivalent ℕ (fun φ => φ.vars.card ≤ k) G H) ∧
    (∀ q : ℕ, CEquivalent (fun φ => φ.qr ≤ q) G H ↔
      LogicallyEquivalent ℕ (fun φ => φ.qr ≤ q) G H) :=
  ⟨fun k => equiv_generic (fun X _ => X.card ≤ k)
      (fun _ _ _ _ h hX _ => (Finset.card_le_card hX).trans h) G H hG hH,
    fun q => equiv_generic (fun _ r => r ≤ q)
      (fun _ _ _ _ h _ hr => hr.trans h) G H hG hH⟩

end Lax382186Proofs.CountingLogicComparison
