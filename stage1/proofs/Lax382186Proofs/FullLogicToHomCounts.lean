import Lax382186.FullLogicToHomCounts
import Lax382186.UniversalQuantifierProducts
import Lax382186.GluingProducts
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Option

/-!
# Lemma 4.7: first-order sentences as linear combinations of homomorphism counts

The proof follows the paper's induction over the formula. A subformula `ψ`
is translated with respect to a finite set `X ⊇ freeVars ψ` of variables,
into `X`-labelled pattern graphs (`Claim`). Conjunction is a gluing product
(Lemma 2.6), disjunction a concatenation, `∃` an elimination of a label, and
`∀` an application of Lemma 4.6. Labels are moved between label types by
renaming (`relabel`) and by adding fresh isolated labelled vertices
(`extendAlong`), both instances of the `extend` rule of construction trees.
-/

namespace Lax382186Proofs.FullLogicToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees Lax382186.SemiringProperties

section Counts

variable {S : Type} [CommSemiring S]

/-- The maps `V(F) → V(G)` sending the vertex labelled `l` to `b l`. -/
abbrev Resp {L : Type} (F : LabelledPattern L) (G : SGraph S) (b : L → G.V) : Type :=
  {f : F.V → G.V // ∀ l, f (F.label l) = b l}

theorem homLabelled_eq_finsum {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F G b = ∑ᶠ f : Resp F G b, mapValue F.toPattern G f.1 :=
  (finsum_subtype_eq_finsum_cond (f := fun f => mapValue F.toPattern G f) _).symm

/-- Counts agree along a value-preserving bijection of label-respecting maps. -/
theorem homLabelled_eq_of_equiv {L L' : Type} (F : LabelledPattern L)
    (F' : LabelledPattern L') (G : SGraph S) (b : L → G.V) (b' : L' → G.V)
    (e : Resp F G b ≃ Resp F' G b')
    (he : ∀ f, mapValue F'.toPattern G (e f).1 = mapValue F.toPattern G f.1) :
    homLabelled F G b = homLabelled F' G b' := by
  rw [homLabelled_eq_finsum, homLabelled_eq_finsum, ← finsum_comp_equiv e]
  exact finsum_congr fun f => (he f).symm

/-- If every vertex is labelled, the only candidate map determines the count. -/
theorem homLabelled_of_surjective {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) (hs : Function.Surjective F.label) (f₀ : F.V → G.V)
    (hf₀ : ∀ l, f₀ (F.label l) = b l) :
    homLabelled F G b = mapValue F.toPattern G f₀ := by
  classical
  unfold homLabelled
  rw [finsum_eq_single _ f₀, finsum_eq_if, if_pos hf₀]
  intro f hf
  rw [finsum_eq_if, if_neg]
  intro h
  apply hf
  funext v
  obtain ⟨l, rfl⟩ := hs v
  rw [h l, hf₀ l]

theorem homLabelled_eq_zero {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) (h : ∀ f : F.V → G.V, ¬ ∀ l, f (F.label l) = b l) :
    homLabelled F G b = 0 := by
  classical
  unfold homLabelled
  exact finsum_eq_zero_of_forall_eq_zero fun f => by rw [finsum_eq_if, if_neg (h f)]

/-- Without labels, the labelled count is the plain count. -/
theorem homLabelled_of_isEmpty {L : Type} [IsEmpty L] (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) : homLabelled F G b = hom F.toPattern G := by
  classical
  unfold homLabelled hom
  exact finsum_congr fun f => by rw [finsum_eq_if, if_pos fun l => isEmptyElim l]

/-! ### Renaming labels -/

/-- Rename the labels along `e : L' → L`. -/
def relabel {L L' : Type} (F : LabelledPattern L) (e : L' → L) : LabelledPattern L' where
  toPattern := F.toPattern
  label := F.label ∘ e

theorem homLabelled_relabel {L L' : Type} (F : LabelledPattern L) (e : L' → L)
    (he : Function.Surjective e) (G : SGraph S) (b : L → G.V) (b' : L' → G.V)
    (hb : ∀ l', b' l' = b (e l')) :
    homLabelled (relabel F e) G b' = homLabelled F G b := by
  classical
  unfold homLabelled
  refine finsum_congr fun f => ?_
  have : (∀ l', f ((relabel F e).label l') = b' l') ↔ ∀ l, f (F.label l) = b l := by
    constructor
    · intro h l
      obtain ⟨l', rfl⟩ := he l
      rw [← hb]
      exact h l'
    · intro h l'
      rw [hb]
      exact h (e l')
  rw [finsum_eq_if, finsum_eq_if]
  exact if_congr this rfl rfl

/-! ### Adding fresh labelled vertices -/

open Classical in
/-- Rename the labels along the injection `e : L → L'` and add, for every
label outside the range of `e`, a fresh isolated vertex carrying it. -/
noncomputable def extendAlong {L L' : Type} [Finite L'] (F : LabelledPattern L)
    (e : L → L') : LabelledPattern L' where
  V := F.V ⊕ {l' : L' // l' ∉ Set.range e}
  nonempty := ⟨Sum.inl (Classical.arbitrary F.V)⟩
  edges := F.edges.map (Sym2.map Sum.inl)
  label l' := if h : l' ∈ Set.range e then Sum.inl (F.label h.choose) else Sum.inr ⟨l', h⟩

theorem extendAlong_label_e {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (he : Function.Injective e) (l : L) :
    (extendAlong F e).label (e l) = Sum.inl (F.label l) := by
  have h : e l ∈ Set.range e := ⟨l, rfl⟩
  simp only [extendAlong, dif_pos h]
  rw [he h.choose_spec]

theorem extendAlong_label_new {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (l' : L') (h : l' ∉ Set.range e) :
    (extendAlong F e).label l' = Sum.inr ⟨l', h⟩ := by
  simp only [extendAlong, dif_neg h]

/-- Label-respecting maps on the extension are those on `F`, extended by the
forced values on the fresh vertices. -/
noncomputable def extendEquiv {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (he : Function.Injective e) (G : SGraph S) (b' : L' → G.V) :
    Resp F G (b' ∘ e) ≃ Resp (extendAlong F e) G b' where
  toFun g := ⟨Sum.elim g.1 (fun r => b' r.1), fun l' => by
    by_cases h : l' ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [extendAlong_label_e F he]
      exact g.2 l
    · rw [extendAlong_label_new F l' h]
      rfl⟩
  invFun f := ⟨f.1 ∘ Sum.inl, fun l => by
    have := f.2 (e l)
    rw [extendAlong_label_e F he] at this
    exact this⟩
  left_inv g := rfl
  right_inv f := by
    refine Subtype.ext (funext fun x => ?_)
    rcases x with v | ⟨l', hl'⟩
    · rfl
    · show b' l' = f.1 (Sum.inr ⟨l', hl'⟩)
      rw [← extendAlong_label_new F l' hl']
      exact (f.2 l').symm

theorem homLabelled_extendAlong {L L' : Type} [Finite L'] (F : LabelledPattern L)
    {e : L → L'} (he : Function.Injective e) (G : SGraph S) (b' : L' → G.V) :
    homLabelled (extendAlong F e) G b' = homLabelled F G (b' ∘ e) := by
  refine (homLabelled_eq_of_equiv F (extendAlong F e) G (b' ∘ e) b'
    (extendEquiv F he G b') fun g => ?_).symm
  simp only [mapValue, extendEquiv, extendAlong, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  induction x using Sym2.ind
  rfl

/-! ### Eliminating a label -/

theorem homLabelled_forget {L : Type} (F : LabelledPattern (Option L)) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F.forget G b = ∑ᶠ v : G.V, homLabelled F G (fun o => o.elim v b) := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite G.V
  have hif : ∀ (p : Prop) (x : S), (∑ᶠ _ : p, x) = if p then x else 0 := fun p x => finsum_eq_if
  simp only [homLabelled, LabelledPattern.forget, hif, finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have key : ∀ v, (∀ o, f (F.label o) = o.elim v b) ↔
      (f (F.label none) = v ∧ ∀ l, f (F.forget.label l) = b l) := by
    intro v
    constructor
    · intro h
      exact ⟨h none, fun l => h (some l)⟩
    · rintro ⟨h₁, h₂⟩ o
      cases o with
      | none => exact h₁
      | some l => exact h₂ l
  simp only [key, ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rfl

end Counts

/-! ### Constructibility -/

theorem constructible_mono {k q : ℕ} {L : Type} {F : LabelledPattern L}
    (h : Constructible k q F) : ∀ {q'}, q ≤ q' → Constructible k q' F := by
  induction h with
  | leaf F hc hs => exact fun _ => Constructible.leaf F hc hs
  | glue _ _ ih₁ ih₂ => exact fun hq => Constructible.glue (ih₁ hq) (ih₂ hq)
  | forget _ ih =>
    intro q' hq
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact Constructible.forget (ih (by omega))
  | extend F' e j hc he hj hed hl hn hf _ ih =>
    exact fun hq => Constructible.extend F' e j hc he hj hed hl hn hf (ih hq)
  | iso hi _ ih => exact fun hq => Constructible.iso hi (ih hq)

theorem constructible_relabel {k q : ℕ} {L L' : Type} [Fintype L'] (F : LabelledPattern L)
    (e : L' ≃ L) (hk : Fintype.card L' ≤ k) (h : Constructible k q F) :
    Constructible k q (relabel F e) :=
  Constructible.extend (relabel F e) e.symm id hk e.symm.injective Function.injective_id
    (by simp [relabel]) (fun l => by simp [relabel]) (fun v hv => absurd ⟨v, rfl⟩ hv)
    (fun l hl => absurd ⟨e l, by simp⟩ hl) h

theorem constructible_extendAlong {k q : ℕ} {L L' : Type} [Fintype L'] (F : LabelledPattern L)
    {e : L → L'} (he : Function.Injective e) (hk : Fintype.card L' ≤ k)
    (h : Constructible k q F) : Constructible k q (extendAlong F e) :=
  Constructible.extend (extendAlong F e) e Sum.inl hk he Sum.inl_injective rfl
    (extendAlong_label_e F he)
    (fun v hv => by
      rcases v with v | ⟨l', hl'⟩
      · exact absurd ⟨v, rfl⟩ hv
      · exact ⟨l', hl', extendAlong_label_new F l' hl'⟩)
    (fun l hl => by
      rw [extendAlong_label_new F l hl]
      rintro ⟨v, hv⟩
      exact Sum.inl_ne_inr hv)
    h

/-! ### Atomic patterns -/

/-- The fully labelled pattern graph on the vertex set `X` with edges `E`. -/
def fullPattern (X : Finset ℕ) (i : X) (E : Multiset (Sym2 X)) : LabelledPattern X where
  V := X
  nonempty := ⟨i⟩
  edges := E
  label := id

/-- The edgeless pattern graph with labels `X` in which only the labels `i`
and `j` share a vertex. -/
def eqPattern (X : Finset ℕ) (i j : X) : LabelledPattern X where
  V := {x : X // x = i ∨ x ≠ j}
  nonempty := ⟨⟨i, Or.inl rfl⟩⟩
  edges := 0
  label x := if h : x = j then ⟨i, Or.inl rfl⟩ else ⟨x, Or.inr h⟩

theorem eqPattern_surjective (X : Finset ℕ) (i j : X) :
    Function.Surjective (eqPattern X i j).label := by
  rintro ⟨x, hx⟩
  by_cases h : x = j
  · refine ⟨j, ?_⟩
    have hxi : x = i := hx.resolve_right (not_not.2 h)
    simp only [eqPattern]
    exact Subtype.ext hxi.symm
  · refine ⟨x, ?_⟩
    simp only [eqPattern, dif_neg h]

theorem constructible_fullPattern {k q : ℕ} (X : Finset ℕ) (i : X) (E : Multiset (Sym2 X))
    (hk : X.card ≤ k) : Constructible k q (fullPattern X i E) :=
  Constructible.leaf (fullPattern X i E) (by simpa using hk) Function.surjective_id

theorem constructible_eqPattern {k q : ℕ} (X : Finset ℕ) (i j : X) (hk : X.card ≤ k) :
    Constructible k q (eqPattern X i j) :=
  Constructible.leaf (eqPattern X i j) (by simpa using hk) (eqPattern_surjective X i j)

section Counts2

variable {S : Type} [CommSemiring S]

theorem homLabelled_fullPattern (X : Finset ℕ) (i : X) (E : Multiset (Sym2 X)) (G : SGraph S)
    (b : X → G.V) :
    homLabelled (fullPattern X i E) G b = (E.map fun e => G.weight (Sym2.map b e)).prod := by
  rw [homLabelled_of_surjective (fullPattern X i E) G b Function.surjective_id b fun _ => rfl]
  rfl

open Classical in
theorem homLabelled_eqPattern (X : Finset ℕ) (i j : X) (G : SGraph S) (b : X → G.V) :
    homLabelled (eqPattern X i j) G b = if b i = b j then 1 else 0 := by
  split_ifs with h
  · rw [homLabelled_of_surjective _ G b (eqPattern_surjective X i j) (fun v => b v.1)]
    · simp [mapValue, eqPattern]
    · intro l
      by_cases hl : l = j
      · subst hl
        simp only [eqPattern]
        exact h
      · simp only [eqPattern, dif_neg hl]
  · refine homLabelled_eq_zero _ G b fun f hf => h ?_
    have hij : i ≠ j := fun hij => h (hij ▸ rfl)
    have h1 := hf i
    have h2 := hf j
    simp [eqPattern, hij] at h1 h2
    rw [← h1, ← h2]

end Counts2

/-! ### The induction -/

/-- The induction claim for a formula `ψ` and a set `X` of variables used as
labels: on `n`-vertex `S`-graphs, `ψ` is a `ℚ`-linear combination of counts of
`X`-labelled `(k, qr ψ)`-constructible pattern graphs. -/
def Claim (S : Type) [CommSemiring S] {A : Type} [CommRing A] [Algebra ℚ A] (ι : S →+* A)
    (k n : ℕ) (ψ : Formula) (X : Finset ℕ) : Prop :=
  ∃ (m : ℕ) (F : Fin m → LabelledPattern X) (α : Fin m → ℚ),
    (∀ t, Constructible k ψ.qr (F t)) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∀ a : ℕ → G.V,
        ∑ t, α t • ι (homLabelled (F t) G (fun x => a x)) = ι (ψ.eval G a)

section Induction

variable {S : Type} [CommSemiring S] {A : Type} [CommRing A] [Algebra ℚ A]

theorem card_le_of_union {X Y : Finset ℕ} {k : ℕ} (h : (X ∪ Y).card ≤ k) : X.card ≤ k :=
  (Finset.card_le_card Finset.subset_union_left).trans h

/-- Common preparation for the two quantifier cases. -/
theorem quant_setup (i : ℕ) (ψ : Formula) (X : Finset ℕ) (hfv : (ψ.freeVars.erase i) ⊆ X)
    {k : ℕ} (hk : (X ∪ insert i ψ.vars).card ≤ k) :
    ψ.freeVars ⊆ insert i X ∧ (insert i X ∪ ψ.vars).card ≤ k := by
  refine ⟨fun x hx => ?_, ?_⟩
  · by_cases hxi : x = i
    · exact hxi ▸ Finset.mem_insert_self i X
    · exact Finset.mem_insert_of_mem (hfv (Finset.mem_erase.2 ⟨hxi, hx⟩))
  · convert hk using 2
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

theorem claim [Nontrivial S] (hc : Cancellative S) (ht : TorsionFree S) (ι : S →+* A)
    (hι : Function.Injective ι) (k n : ℕ) :
    ∀ (ψ : Formula) (X : Finset ℕ), ψ.freeVars ⊆ X → (X ∪ ψ.vars).card ≤ k →
      Claim S ι k n ψ X := by
  intro ψ
  induction ψ with
  | rel i j =>
    intro X hfv hk
    have hi : i ∈ X := hfv (by simp [Formula.freeVars])
    have hj : j ∈ X := hfv (by simp [Formula.freeVars])
    refine ⟨1, fun _ => fullPattern X ⟨i, hi⟩ {s(⟨i, hi⟩, ⟨j, hj⟩)}, fun _ => 1,
      fun _ => constructible_fullPattern _ _ _ (card_le_of_union hk), fun G _ a => ?_⟩
    simp [homLabelled_fullPattern, Formula.eval, SGraph.weight]
  | eq i j =>
    intro X hfv hk
    have hi : i ∈ X := hfv (by simp [Formula.freeVars])
    have hj : j ∈ X := hfv (by simp [Formula.freeVars])
    refine ⟨1, fun _ => eqPattern X ⟨i, hi⟩ ⟨j, hj⟩, fun _ => 1,
      fun _ => constructible_eqPattern _ _ _ (card_le_of_union hk), fun G _ a => ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, one_smul, homLabelled_eqPattern,
      Formula.eval]
  | ne i j =>
    intro X hfv hk
    have hi : i ∈ X := hfv (by simp [Formula.freeVars])
    have hj : j ∈ X := hfv (by simp [Formula.freeVars])
    let i' : X := ⟨i, hi⟩
    let j' : X := ⟨j, hj⟩
    refine ⟨2, ![fullPattern X i' 0, eqPattern X i' j'], ![1, -1],
      fun t => ?_, fun G _ a => ?_⟩
    · fin_cases t
      · exact constructible_fullPattern X i' 0 (card_le_of_union hk)
      · exact constructible_eqPattern X i' j' (card_le_of_union hk)
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        homLabelled_fullPattern, homLabelled_eqPattern, Formula.eval]
      split_ifs <;> simp
  | and φ ψ ihφ ihψ =>
    intro X hfv hk
    have hk₁ : (X ∪ φ.vars).card ≤ k := (Finset.card_le_card (by
      intro x; simp only [Finset.mem_union, Formula.vars]; tauto)).trans hk
    have hk₂ : (X ∪ ψ.vars).card ≤ k := (Finset.card_le_card (by
      intro x; simp only [Finset.mem_union, Formula.vars]; tauto)).trans hk
    obtain ⟨m₁, F₁, α₁, hF₁, h₁⟩ :=
      ihφ X (fun x hx => hfv (by simp [Formula.freeVars, hx])) hk₁
    obtain ⟨m₂, F₂, α₂, hF₂, h₂⟩ :=
      ihψ X (fun x hx => hfv (by simp [Formula.freeVars, hx])) hk₂
    refine ⟨m₁ * m₂, fun t => (F₁ (finProdFinEquiv.symm t).1).glue (F₂ (finProdFinEquiv.symm t).2),
      fun t => α₁ (finProdFinEquiv.symm t).1 * α₂ (finProdFinEquiv.symm t).2,
      fun t => Constructible.glue (constructible_mono (hF₁ _) (le_max_left _ _))
        (constructible_mono (hF₂ _) (le_max_right _ _)), fun G hG a => ?_⟩
    rw [Formula.eval, map_mul, ← h₁ G hG a, ← h₂ G hG a, Finset.sum_mul_sum,
      ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv finProdFinEquiv.symm _ _ fun t => ?_
    rw [← Lax382186.GluingProducts.homLabelled_glue, map_mul, smul_mul_smul_comm]
  | or φ ψ ihφ ihψ =>
    intro X hfv hk
    have hk₁ : (X ∪ φ.vars).card ≤ k := (Finset.card_le_card (by
      intro x; simp only [Finset.mem_union, Formula.vars]; tauto)).trans hk
    have hk₂ : (X ∪ ψ.vars).card ≤ k := (Finset.card_le_card (by
      intro x; simp only [Finset.mem_union, Formula.vars]; tauto)).trans hk
    obtain ⟨m₁, F₁, α₁, hF₁, h₁⟩ :=
      ihφ X (fun x hx => hfv (by simp [Formula.freeVars, hx])) hk₁
    obtain ⟨m₂, F₂, α₂, hF₂, h₂⟩ :=
      ihψ X (fun x hx => hfv (by simp [Formula.freeVars, hx])) hk₂
    refine ⟨m₁ + m₂, Fin.append F₁ F₂, Fin.append α₁ α₂, fun t => ?_, fun G hG a => ?_⟩
    · refine Fin.addCases (fun t => ?_) (fun t => ?_) t
      · rw [Fin.append_left]
        exact constructible_mono (hF₁ t) (le_max_left _ _)
      · rw [Fin.append_right]
        exact constructible_mono (hF₂ t) (le_max_right _ _)
    · rw [Formula.eval, map_add, ← h₁ G hG a, ← h₂ G hG a, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right]
  | ex i ψ ih =>
    intro X hfv hk
    obtain ⟨hfv', hk'⟩ := quant_setup i ψ X hfv hk
    obtain ⟨m, F, α, hF, h⟩ := ih (insert i X) hfv' hk'
    let i₀ : (insert i X : Finset ℕ) := ⟨i, Finset.mem_insert_self i X⟩
    let W := {x : (insert i X : Finset ℕ) // x ≠ i₀}
    let eW : W → X := fun w => ⟨w.1.1, (Finset.mem_insert.1 w.1.2).resolve_left
      fun h => w.2 (Subtype.ext h)⟩
    have heW : Function.Injective eW := fun w w' hw => by
      simp only [eW, Subtype.mk.injEq] at hw
      exact Subtype.ext (Subtype.ext hw)
    let E := Equiv.optionSubtypeNe i₀
    have hcardX : Fintype.card X ≤ k := by simpa using card_le_of_union hk
    have hcardX' : Fintype.card (Option W) ≤ k := by
      rw [Fintype.card_congr E]; simpa using card_le_of_union hk'
    refine ⟨m, fun t => extendAlong (relabel (F t) E).forget eW, α,
      fun t => constructible_extendAlong _ heW hcardX
        (Constructible.forget (constructible_relabel _ E hcardX' (hF t))), fun G hG a => ?_⟩
    have := Fintype.ofFinite G.V
    have key : ∀ t, homLabelled (extendAlong (relabel (F t) E).forget eW) G (fun x => a x) =
        ∑ v, homLabelled (F t) G (fun x => Function.update a i v x) := by
      intro t
      rw [homLabelled_extendAlong _ heW, homLabelled_forget, finsum_eq_sum_of_fintype]
      refine Finset.sum_congr rfl fun v _ => homLabelled_relabel _ _ E.surjective _ _ _ ?_
      intro o
      cases o with
      | none => simp [E, i₀]
      | some w =>
        have hw : w.1.1 ≠ i := fun h => w.2 (Subtype.ext h)
        simp [E, eW, Function.update_of_ne hw]
    simp only [key, Formula.eval, finsum_eq_sum_of_fintype, map_sum, Finset.smul_sum,
      ← h G hG]
    exact Finset.sum_comm
  | all i ψ ih =>
    intro X hfv hk
    obtain ⟨hfv', hk'⟩ := quant_setup i ψ X hfv hk
    obtain ⟨m, F, α, hF, h⟩ := ih (insert i X) hfv' hk'
    let i₀ : (insert i X : Finset ℕ) := ⟨i, Finset.mem_insert_self i X⟩
    let W := {x : (insert i X : Finset ℕ) // x ≠ i₀}
    let eW : W → X := fun w => ⟨w.1.1, (Finset.mem_insert.1 w.1.2).resolve_left
      fun h => w.2 (Subtype.ext h)⟩
    have heW : Function.Injective eW := fun w w' hw => by
      simp only [eW, Subtype.mk.injEq] at hw
      exact Subtype.ext (Subtype.ext hw)
    let E := Equiv.optionSubtypeNe i₀
    let ρ : Fin (Fintype.card W) ≃ W := (Fintype.equivFin W).symm
    let τ : Fin (Fintype.card W + 1) ≃ (insert i X : Finset ℕ) :=
      (finSuccEquivLast.trans (Equiv.optionCongr ρ)).trans E
    have hcardX : Fintype.card X ≤ k := by simpa using card_le_of_union hk
    have hcardτ : Fintype.card (Fin (Fintype.card W + 1)) ≤ k := by
      rw [Fintype.card_congr τ]; simpa using card_le_of_union hk'
    have hcardW : Fintype.card W ≤ k := by
      rw [Fintype.card_fin] at hcardτ; omega
    obtain ⟨m', F', α', hF', h'⟩ :=
      Lax382186.UniversalQuantifierProducts.exists_linear_combination hc ht ι hι
        (Fintype.card W) k ψ.qr n m (fun t => relabel (F t) τ) α
        (fun t => constructible_relabel _ τ hcardτ (hF t))
    refine ⟨m', fun t => extendAlong (relabel (F' t) ρ.symm) eW, α',
      fun t => constructible_extendAlong _ heW hcardX
        (constructible_relabel _ ρ.symm hcardW (hF' t)), fun G hG a => ?_⟩
    have := Fintype.ofFinite G.V
    let b : Fin (Fintype.card W) → G.V := fun s => a (ρ s).1.1
    have key : ∀ t, homLabelled (extendAlong (relabel (F' t) ρ.symm) eW) G (fun x => a x) =
        homLabelled (F' t) G b := by
      intro t
      rw [homLabelled_extendAlong _ heW]
      exact homLabelled_relabel _ _ ρ.symm.surjective _ _ _ fun w => by simp [b, eW]
    have key' : ∀ v t, homLabelled (relabel (F t) τ) G (Fin.snoc (α := fun _ => G.V) b v) =
        homLabelled (F t) G (fun x => Function.update a i v x) := by
      intro v t
      refine homLabelled_relabel _ _ τ.surjective _ _ _ fun s => ?_
      refine Fin.lastCases ?_ (fun s => ?_) s
      · simp only [τ, Equiv.trans_apply, finSuccEquivLast_last, Equiv.optionCongr_apply,
          Option.map_none, Fin.snoc_last]
        show v = Function.update a i v i
        simp
      · have hs : (ρ s).1.1 ≠ i := fun h => (ρ s).2 (Subtype.ext h)
        simp only [τ, Equiv.trans_apply, finSuccEquivLast_castSucc, Equiv.optionCongr_apply,
          Option.map_some, Fin.snoc_castSucc]
        show a (ρ s).1.1 = Function.update a i v (ρ s).1.1
        rw [Function.update_of_ne hs]
    simp only [key]
    rw [← h' G hG b]
    simp only [key', Formula.eval, finprod_eq_prod_of_fintype, map_prod, h G hG]

end Induction

/--
---
conclusion: Lax382186.FullLogicToHomCounts.exists_linear_combination
---
Induction over the formula, translating each subformula into labelled
pattern graphs whose labels are a set of variables containing its free
variables: gluing products (Lemma 2.6) for `∧`, concatenation for `∨`, label
elimination for `∃` and Lemma 4.6 for `∀`, with labels renamed and fresh
labelled vertices added via the `extend` rule; for the sentence the label set
is empty.
-/
theorem exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S)
    {A : Type} [CommRing A] [Algebra ℚ A] (ι : S →+* A) (hι : Function.Injective ι)
    (k q n : ℕ) (φ : Formula) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℚ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∑ i, α i • ι (hom (F i) G) = ι (φ.value G) := by
  obtain ⟨m, F, α, hF, h⟩ := claim hc ht ι hι k n φ ∅
    (by rw [Formula.IsSentence] at hs; rw [hs]) (by simpa using hk)
  refine ⟨m, fun t => (F t).toPattern, α, fun t => ?_, fun G hG => ?_⟩
  · have hne : ∀ l : (∅ : Finset ℕ), False := fun l => Finset.notMem_empty _ l.2
    exact Constructible.extend (F t).toPattern.unlabelled (fun l => (hne l).elim) id
      (by simp) (fun l => (hne l).elim) Function.injective_id
      (by simp [Pattern.unlabelled]) (fun l => (hne l).elim)
      (fun v hv => absurd ⟨v, rfl⟩ hv) (fun l => l.elim) (constructible_mono (hF t) hq)
  · rw [Formula.value, ← h G hG]
    have : IsEmpty (∅ : Finset ℕ) := ⟨fun l => Finset.notMem_empty _ l.2⟩
    exact Finset.sum_congr rfl fun t _ => by rw [homLabelled_of_isEmpty]

end Lax382186Proofs.FullLogicToHomCounts
