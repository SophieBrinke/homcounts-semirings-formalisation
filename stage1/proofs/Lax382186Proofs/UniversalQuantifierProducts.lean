import Lax382186.UniversalQuantifierProducts
import Lax382186.GluingProducts
import Lax382186.PartitionInversion
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.Module.NatInt
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.SetTheory.Cardinal.NatCard

namespace Lax382186Proofs.UniversalQuantifierProducts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.ConstructionTrees Lax382186.SemiringProperties

/-! ### Labelled counts as finite sums -/

section counts

variable {S : Type} [CommSemiring S]

theorem homLabelled_eq_sum {L : Type} (F : LabelledPattern L) (G : SGraph S) (b : L → G.V)
    [Fintype F.V] [Fintype G.V] [DecidableEq G.V] [Fintype (F.V → G.V)]
    [DecidablePred fun f : F.V → G.V => ∀ l, f (F.label l) = b l] :
    homLabelled F G b =
      ∑ f : F.V → G.V, if ∀ l, f (F.label l) = b l then mapValue F.toPattern G f else 0 := by
  unfold homLabelled
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun f _ => finsum_eq_if

/-- Renaming the labels of a labelled pattern graph along `e : L' → L`. -/
def relabel {L L' : Type} (F : LabelledPattern L) (e : L' → L) : LabelledPattern L' :=
  { toPattern := F.toPattern, label := F.label ∘ e }

theorem homLabelled_relabel {L L' : Type} (F : LabelledPattern L) (e : L' → L)
    (he : Function.Surjective e) (G : SGraph S) (c : L → G.V) :
    homLabelled (relabel F e) G (c ∘ e) = homLabelled F G c := by
  unfold homLabelled
  refine finsum_congr fun f => ?_
  have : (∀ l', f (F.label (e l')) = c (e l')) = ∀ l, f (F.label l) = c l := by
    apply propext
    constructor
    · intro h l
      obtain ⟨l', rfl⟩ := he l
      exact h l'
    · intro h l'
      exact h (e l')
  change (∑ᶠ (_ : ∀ l', f (F.label (e l')) = c (e l')), _) = _
  rw [this]
  rfl

/-- Summing over the vertex of the label `none` removes that label. -/
theorem sum_homLabelled_forget {L : Type} (K : LabelledPattern (Option L)) (G : SGraph S)
    (b : L → G.V) :
    ∑ᶠ v : G.V, homLabelled K G (fun o => o.elim v b) = homLabelled K.forget G b := by
  classical
  let := Fintype.ofFinite G.V
  let := Fintype.ofFinite K.V
  rw [finsum_eq_sum_of_fintype]
  simp_rw [homLabelled_eq_sum]
  let : Fintype K.forget.V := ‹Fintype K.V›
  rw [Finset.sum_comm, homLabelled_eq_sum (F := K.forget) (G := G) (b := b)]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun f => ?_
  have hiff : ∀ v, (∀ o, f (K.label o) = o.elim v b) ↔
      (f (K.label none) = v ∧ ∀ l, f (K.forget.label l) = b l) := by
    intro v
    constructor
    · intro h
      exact ⟨h none, fun l => h (some l)⟩
    · rintro ⟨h1, h2⟩ o
      cases o with
      | none => exact h1
      | some l => exact h2 l
  simp_rw [hiff, ite_and]
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, if_true]
  rfl

end counts

/-! ### Iterated gluing products and constructibility -/

section glue

variable {S : Type} [CommSemiring S]

/-- The gluing product of `F₀` with all members of a list. -/
def glueList {L : Type} (F₀ : LabelledPattern L) : List (LabelledPattern L) → LabelledPattern L
  | [] => F₀
  | F :: Fs => (glueList F₀ Fs).glue F

theorem homLabelled_glueList {L : Type} (F₀ : LabelledPattern L)
    (Fs : List (LabelledPattern L)) (G : SGraph S) (b : L → G.V) :
    homLabelled (glueList F₀ Fs) G b =
      homLabelled F₀ G b * (Fs.map fun F => homLabelled F G b).prod := by
  induction Fs with
  | nil => simp [glueList]
  | cons F Fs ih =>
    rw [glueList, ← Lax382186.GluingProducts.homLabelled_glue, ih, List.map_cons,
      List.prod_cons]
    ring

theorem constructible_glueList {k q : ℕ} {L : Type} {F₀ : LabelledPattern L}
    {Fs : List (LabelledPattern L)} (h₀ : Constructible k q F₀)
    (hs : ∀ F ∈ Fs, Constructible k q F) : Constructible k q (glueList F₀ Fs) := by
  induction Fs with
  | nil => exact h₀
  | cons F Fs ih =>
    exact Constructible.glue (ih fun F' hF' => hs F' (List.mem_cons_of_mem _ hF'))
      (hs F List.mem_cons_self)

open Classical in
/-- The gluing product of a finite family, starting from the member `i₀`. -/
noncomputable def glueAll {L ι : Type} [Fintype ι] (P : ι → LabelledPattern L) (i₀ : ι) :
    LabelledPattern L :=
  glueList (P i₀) ((Finset.univ.erase i₀).toList.map P)

theorem homLabelled_glueAll {L ι : Type} [Fintype ι] (P : ι → LabelledPattern L) (i₀ : ι)
    (G : SGraph S) (b : L → G.V) :
    homLabelled (glueAll P i₀) G b = ∏ i, homLabelled (P i) G b := by
  classical
  rw [glueAll, homLabelled_glueList, List.map_map, Finset.prod_map_toList]
  exact Finset.mul_prod_erase _ (fun i => homLabelled (P i) G b) (Finset.mem_univ i₀)

theorem constructible_glueAll {k q : ℕ} {L ι : Type} [Fintype ι] {P : ι → LabelledPattern L}
    (i₀ : ι) (h : ∀ i, Constructible k q (P i)) : Constructible k q (glueAll P i₀) := by
  classical
  refine constructible_glueList (h i₀) fun F hF => ?_
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hF
  exact h i

/-- Constructible pattern graphs carry at most `k` labels. -/
theorem card_le {k q : ℕ} {L : Type} {F : LabelledPattern L} (h : Constructible k q F) :
    Finite L ∧ Nat.card L ≤ k := by
  induction h with
  | leaf F card_le surj => exact ⟨inferInstance, by rwa [Nat.card_eq_fintype_card]⟩
  | glue _ _ ih _ => exact ih
  | @forget _ L₀ _ _ ih =>
    obtain ⟨hfin, hle⟩ := ih
    have : Finite L₀ := Finite.of_injective some (Option.some_injective _)
    refine ⟨this, ?_⟩
    rw [Finite.card_option] at hle
    omega
  | extend F' e j card_le => exact ⟨inferInstance, by rwa [Nat.card_eq_fintype_card]⟩
  | iso _ _ ih => exact ih

theorem constructible_relabel {k q : ℕ} {L L' : Type} [Fintype L'] {F : LabelledPattern L}
    (e : L ≃ L') (hk : Fintype.card L' ≤ k) (h : Constructible k q F) :
    Constructible k q (relabel F e.symm) :=
  Constructible.extend (relabel F e.symm) e (fun x => x) hk e.injective (fun _ _ h => h)
    (by simp [relabel]) (fun l => by simp [relabel]) (fun v hv => (hv ⟨v, rfl⟩).elim)
    (fun l hl => (hl (e.surjective l)).elim) h

end glue

/-! ### The pattern graphs `Π^π_{ℓ+1}(F_{H(1)}, …, F_{H(n)})` -/

section patterns

open Classical

variable {ℓ m n : ℕ}

/-- `F` with labels `Option (Fin ℓ)`, the last label `a_{ℓ+1}` becoming `none`. -/
def optPat (F : LabelledPattern (Fin (ℓ + 1))) : LabelledPattern (Option (Fin ℓ)) :=
  relabel F finSuccEquivLast.symm

theorem homLabelled_optPat {S : Type} [CommSemiring S] (F : LabelledPattern (Fin (ℓ + 1)))
    (G : SGraph S) (b : Fin ℓ → G.V) (v : G.V) :
    homLabelled (optPat F) G (fun o => o.elim v b) =
      homLabelled F G (Fin.snoc (α := fun _ => G.V) b v) := by
  have : (fun o : Option (Fin ℓ) => o.elim v b) =
      (Fin.snoc (α := fun _ => G.V) b v) ∘ finSuccEquivLast.symm := by
    funext o
    cases o <;> simp
  rw [this, optPat, homLabelled_relabel _ _ (Equiv.surjective _)]

/-- The gluing product over the block `P` of `π` of the patterns `F (H x)`, `x ∈ P`. -/
noncomputable def blockPat (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (H : Fin n → Fin m)
    (π : Setoid (Fin n)) (P : Quotient π) : LabelledPattern (Option (Fin ℓ)) :=
  glueAll (fun x : {x // Quotient.mk π x = P} => optPat (F (H x.1))) ⟨P.out, Quotient.out_eq P⟩

/-- `Π^π_{ℓ+1}(F_{H(1)}, …, F_{H(n)})`: the gluing product over the blocks `P` of `π`
of the gluing product over `P` with the last label removed. -/
noncomputable def partPat (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (H : Fin n → Fin m)
    (π : Setoid (Fin n)) (x₀ : Fin n) : LabelledPattern (Fin ℓ) :=
  glueAll (fun P => (blockPat F H π P).forget) (Quotient.mk π x₀)

theorem constructible_partPat {k q : ℕ} (hk : ℓ + 1 ≤ k)
    {F : Fin m → LabelledPattern (Fin (ℓ + 1))} (hF : ∀ i, Constructible k q (F i))
    (H : Fin n → Fin m) (π : Setoid (Fin n)) (x₀ : Fin n) :
    Constructible k (q + 1) (partPat F H π x₀) := by
  refine constructible_glueAll _ fun P => Constructible.forget ?_
  refine constructible_glueAll _ fun x => ?_
  exact constructible_relabel _ (by simpa using hk) (hF _)

theorem homLabelled_partPat {S : Type} [CommSemiring S]
    (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (H : Fin n → Fin m) (π : Setoid (Fin n))
    (x₀ : Fin n) (G : SGraph S) (b : Fin ℓ → G.V) :
    homLabelled (partPat F H π x₀) G b =
      ∏ P : Quotient π, ∑ᶠ v : G.V, ∏ x : {x // Quotient.mk π x = P},
        homLabelled (F (H x.1)) G (Fin.snoc (α := fun _ => G.V) b v) := by
  rw [partPat, homLabelled_glueAll]
  refine Finset.prod_congr rfl fun P _ => ?_
  rw [← sum_homLabelled_forget]
  refine finsum_congr fun v => ?_
  rw [blockPat, homLabelled_glueAll]
  exact Finset.prod_congr rfl fun x _ => homLabelled_optPat _ _ _ _

/-- The sum over all maps from the blocks of `π` is the count of `Π^π_{ℓ+1}`. -/
theorem finsum_quotient {S : Type} [CommSemiring S] {A : Type} [CommRing A] (ι : S →+* A)
    (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (H : Fin n → Fin m) (π : Setoid (Fin n))
    (x₀ : Fin n) (G : SGraph S) (b : Fin ℓ → G.V) :
    ∑ᶠ g : Quotient π → G.V, ∏ x, ι (homLabelled (F (H x)) G
        (Fin.snoc (α := fun _ => G.V) b ((g ∘ Quotient.mk π) x))) =
      ι (homLabelled (partPat F H π x₀) G b) := by
  let := Fintype.ofFinite G.V
  rw [finsum_eq_sum_of_fintype]
  simp_rw [← map_prod]
  rw [← map_sum, homLabelled_partPat]
  congr 1
  calc _ = ∑ g : Quotient π → G.V, ∏ P : Quotient π, ∏ x : {x // Quotient.mk π x = P},
        homLabelled (F (H x.1)) G (Fin.snoc (α := fun _ => G.V) b (g P)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [← Fintype.prod_fiberwise (Quotient.mk π)]
          refine Finset.prod_congr rfl fun P _ => Finset.prod_congr rfl fun x _ => ?_
          simp only [Function.comp_apply, x.2]
    _ = _ := by
          rw [Finset.prod_congr rfl fun P _ => finsum_eq_sum_of_fintype _, Fintype.prod_sum]

end patterns

/-! ### The main lemma -/

/-- There are only finitely many partitions of a finite set. -/
theorem finite_setoid (A : Type) [Finite A] : Finite (Setoid A) :=
  Finite.of_injective (fun s : Setoid A => s.r) fun s t h =>
    Setoid.ext fun a b => by
      rw [show s.r = t.r from h]

/-- Sums over injective maps are sums over embeddings. -/
theorem finsum_injective_eq {α β M : Type} [Fintype α] [Fintype β] [AddCommMonoid M]
    (p : (α → β) → M) :
    ∑ᶠ (h : α → β) (_ : Function.Injective h), p h = ∑ h : α ↪ β, p h := by
  classical
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_if]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := Function.Injective) _ (fun h => by simp)]
  exact Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding _ _) _ _
    (fun _ => rfl)

open Lax382186.PartitionInversion in
/--
---
conclusion: Lax382186.UniversalQuantifierProducts.exists_linear_combination
---
Expand the product into a sum over `H : V(G) → [m]`, average over the `n!` bijections
`[n] → V(G)`, apply Möbius inversion (Lemma C.2) to the sum over injective maps, and
recognise each sum over maps from the blocks of a partition `π` as the count of the
pattern `Π^π_{ℓ+1}` (gluing products, Lemma 2.6, and removal of the last label).
-/
theorem exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (_hc : Cancellative S) (_ht : TorsionFree S)
    {A : Type} [CommRing A] [Algebra ℚ A] (ι : S →+* A) (_hι : Function.Injective ι)
    (ℓ k q n m : ℕ) (F : Fin m → LabelledPattern (Fin (ℓ + 1))) (α : Fin m → ℚ)
    (hF : ∀ i, Constructible k q (F i)) :
    ∃ (m' : ℕ) (F' : Fin m' → LabelledPattern (Fin ℓ)) (α' : Fin m' → ℚ),
      (∀ j, Constructible k (q + 1) (F' j)) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∀ b : Fin ℓ → G.V,
        ∏ᶠ v : G.V, ∑ i, α i • ι (homLabelled (F i) G (Fin.snoc (α := fun _ => G.V) b v)) =
          ∑ j, α' j • ι (homLabelled (F' j) G b) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, Fin.elim0, Fin.elim0, fun j => j.elim0, fun G hG => ?_⟩
    exact absurd hG (Nat.card_pos (α := G.V)).ne'
  let x₀ : Fin n := ⟨0, hn⟩
  have : Finite (Setoid (Fin n)) := finite_setoid _
  let := Fintype.ofFinite (Setoid (Fin n))
  let T := (Fin n → Fin m) × Setoid (Fin n)
  let eT : T ≃ Fin (Nat.card T) := Finite.equivFin T
  let coef : T → ℚ := fun t => (∏ x, α (t.1 x)) * (moebius t.2 : ℚ) / (n.factorial : ℚ)
  refine ⟨Nat.card T, fun j => partPat F (eT.symm j).1 (eT.symm j).2 x₀,
    fun j => coef (eT.symm j), fun j => ?_, fun G hG b => ?_⟩
  · have hk : ℓ + 1 ≤ k := by
      have := (card_le (hF ((eT.symm j).1 x₀))).2
      simpa using this
    exact constructible_partPat hk hF _ _ _
  let := Fintype.ofFinite G.V
  have hcard : Fintype.card G.V = n := by rw [← Nat.card_eq_fintype_card]; exact hG
  let c : Fin m → G.V → A := fun i v => ι (homLabelled (F i) G (Fin.snoc (α := fun _ => G.V) b v))
  change ∏ᶠ v : G.V, ∑ i, α i • c i v = _
  rw [finprod_eq_prod_of_fintype,
    Fintype.sum_equiv eT.symm _ (fun t => coef t • ι (homLabelled (partPat F t.1 t.2 x₀) G b))
      (fun _ => rfl)]
  -- expanding the product, for every bijection `h : [n] → V(G)`
  have key : ∀ h : Fin n ↪ G.V, ∏ v, ∑ i, α i • c i v =
      ∑ H : Fin n → Fin m, (∏ x, α (H x)) • ∏ x, c (H x) (h x) := by
    intro h
    have hb : Function.Bijective h :=
      (Fintype.bijective_iff_injective_and_card h).2 ⟨h.injective, by simp [hcard]⟩
    rw [← Fintype.prod_bijective h hb (fun x => ∑ i, α i • c i (h x)) _ (fun _ => rfl),
      Fintype.prod_sum]
    refine Finset.sum_congr rfl fun H _ => ?_
    simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
  -- Möbius inversion
  have hmob : ∀ H : Fin n → Fin m, ∑ h : Fin n ↪ G.V, ∏ x, c (H x) (h x) =
      ∑ π : Setoid (Fin n), (moebius π : ℚ) • ι (homLabelled (partPat F H π x₀) G b) := by
    intro H
    rw [← finsum_injective_eq (fun h : Fin n → G.V => ∏ x, c (H x) (h x)),
      sum_injective_eq, finsum_eq_sum_of_fintype]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [Int.cast_smul_eq_zsmul]
    congr 1
    exact finsum_quotient ι F H π x₀ G b
  have hsum : ((n.factorial : ℚ)) • ∏ v, ∑ i, α i • c i v =
      ∑ H : Fin n → Fin m, (∏ x, α (H x)) •
        ∑ π : Setoid (Fin n), (moebius π : ℚ) • ι (homLabelled (partPat F H π x₀) G b) := by
    have h1 : ∑ _h : Fin n ↪ G.V, ∏ v, ∑ i, α i • c i v =
        ((n.factorial : ℚ)) • ∏ v, ∑ i, α i • c i v := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, hcard,
        Fintype.card_fin, Nat.descFactorial_self, Nat.cast_smul_eq_nsmul]
    rw [← h1, Finset.sum_congr rfl fun h _ => key h, Finset.sum_comm]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Finset.smul_sum, hmob]
  have hn! : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  rw [← inv_smul_smul₀ hn! (∏ v, ∑ i, α i • c i v), hsum, Fintype.sum_prod_type,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun H _ => ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [smul_smul, smul_smul]
  congr 1
  simp only [coef]
  ring

end Lax382186Proofs.UniversalQuantifierProducts
