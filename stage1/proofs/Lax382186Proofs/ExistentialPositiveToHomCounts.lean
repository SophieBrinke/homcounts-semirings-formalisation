import Lax382186.ExistentialPositiveToHomCounts
import Lax382186.GluingProducts
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

namespace Lax382186Proofs.ExistentialPositiveToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees

variable {S : Type} [CommSemiring S]

/-- The maps `V(F) → V(G)` sending the vertex labelled `l` to `b l`. -/
abbrev Resp {L : Type} (F : LabelledPattern L) (G : SGraph S) (b : L → G.V) : Type :=
  {f : F.V → G.V // ∀ l, f (F.label l) = b l}

/-- The labelled count as a sum over the label-respecting maps. -/
theorem homLabelled_eq_finsum {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F G b = ∑ᶠ f : Resp F G b, mapValue F.toPattern G f.1 :=
  (finsum_subtype_eq_finsum_cond (f := fun f => mapValue F.toPattern G f) _).symm

/-! ### Relabelling along a bijection of label sets -/

/-- Rename the labels of `F` along a bijection `σ`. -/
def relabel {L L' : Type} (F : LabelledPattern L) (σ : L' ≃ L) : LabelledPattern L' where
  toPattern := F.toPattern
  label := F.label ∘ σ

theorem constructible_relabel {k q : ℕ} {L L' : Type} [Fintype L'] {F : LabelledPattern L}
    (σ : L' ≃ L) (hcard : Fintype.card L' ≤ k) (hF : Constructible k q F) :
    Constructible k q (relabel F σ) := by
  refine Constructible.extend (F := F) (relabel F σ) σ.symm id hcard σ.symm.injective
    Function.injective_id ?_ ?_ ?_ ?_ hF
  · simp [relabel]
  · intro l; simp [relabel]
  · intro v hv; exact (hv ⟨v, rfl⟩).elim
  · intro l hl; exact (hl ⟨σ l, by simp⟩).elim

theorem homLabelled_relabel {L L' : Type} (F : LabelledPattern L) (σ : L' ≃ L)
    (G : SGraph S) (b : L → G.V) :
    homLabelled (relabel F σ) G (b ∘ σ) = homLabelled F G b := by
  unfold homLabelled
  refine finsum_congr fun (f : F.V → G.V) => ?_
  have h : (∀ l', f ((relabel F σ).label l') = (b ∘ σ) l') ↔ ∀ l, f (F.label l) = b l :=
    ⟨fun h l => by simpa [relabel] using h (σ.symm l), fun h l' => h (σ l')⟩
  rw [propext h]
  rfl

/-! ### Extension by fresh isolated labelled vertices -/

/-- Extend an `A`-labelled pattern graph to a `B`-labelled one: every label of
`B` not in `A` sits on a fresh isolated vertex. -/
def ext {A B : Finset ℕ} (F : LabelledPattern A) : LabelledPattern B where
  V := F.V ⊕ {l : B // l.1 ∉ A}
  edges := F.edges.map (Sym2.map Sum.inl)
  label l := if h : l.1 ∈ A then Sum.inl (F.label ⟨l.1, h⟩) else Sum.inr ⟨l, h⟩

theorem constructible_ext {k q : ℕ} {A B : Finset ℕ} (hAB : A ⊆ B) (hB : B.card ≤ k)
    {F : LabelledPattern A} (hF : Constructible k q F) :
    Constructible k q (ext (B := B) F) := by
  refine Constructible.extend (F := F) (ext F) (fun l => ⟨l.1, hAB l.2⟩) Sum.inl
    ((Fintype.card_coe B).trans_le hB) ?_ Sum.inl_injective rfl ?_ ?_ ?_ hF
  · intro l l' h
    exact Subtype.ext (by simpa using congrArg Subtype.val h)
  · intro l; simp [ext, l.2]
  · rintro (v | ⟨l, hl⟩) hv
    · exact (hv ⟨v, rfl⟩).elim
    · refine ⟨l, ?_, ?_⟩
      · rintro ⟨l', hl'⟩
        exact hl (by rw [← hl']; exact l'.2)
      · simp [ext, hl]
  · intro l hl
    have hA : l.1 ∉ A := fun h => hl ⟨⟨l.1, h⟩, rfl⟩
    simp only [ext, hA, dif_neg, not_false_eq_true]
    rintro ⟨x, hx⟩
    cases hx

/-- Label-respecting maps on the extension correspond to label-respecting maps
on the original pattern graph. -/
def extEquiv {A B : Finset ℕ} (hAB : A ⊆ B) (F : LabelledPattern A) (G : SGraph S)
    (b : B → G.V) :
    Resp (ext (B := B) F) G b ≃ Resp F G (fun l => b ⟨l.1, hAB l.2⟩) where
  toFun f := ⟨f.1 ∘ Sum.inl, fun l => by
    have := f.2 ⟨l.1, hAB l.2⟩
    simpa [ext, l.2] using this⟩
  invFun g := ⟨Sum.elim g.1 (fun x => b x.1), fun l => by
    by_cases h : l.1 ∈ A
    · simpa [ext, h] using g.2 ⟨l.1, h⟩
    · simp [ext, h]⟩
  left_inv f := by
    apply Subtype.ext
    funext x
    rcases x with x | ⟨l, hl⟩
    · rfl
    · have := f.2 l
      simp only [ext, hl, dif_neg, not_false_eq_true] at this
      exact this.symm
  right_inv g := rfl

theorem mapValue_ext {A B : Finset ℕ} (F : LabelledPattern A) (G : SGraph S)
    (f : (ext (B := B) F).V → G.V) :
    mapValue (ext (B := B) F).toPattern G f = mapValue F.toPattern G (f ∘ Sum.inl) := by
  simp only [mapValue, ext, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e using Sym2.ind
  rfl

theorem homLabelled_ext {A B : Finset ℕ} (hAB : A ⊆ B) (F : LabelledPattern A)
    (G : SGraph S) (b : B → G.V) :
    homLabelled (ext (B := B) F) G b = homLabelled F G (fun l => b ⟨l.1, hAB l.2⟩) := by
  rw [homLabelled_eq_finsum, homLabelled_eq_finsum, ← finsum_comp_equiv (extEquiv hAB F G b)]
  refine finsum_congr fun f => ?_
  rw [mapValue_ext]
  rfl

/-! ### Removing a label -/

/-- Label-respecting maps on `F.forget` correspond to pairs of a value `v` for
the removed label and a map respecting all labels of `F`. -/
def forgetEquiv {L : Type} (F : LabelledPattern (Option L)) (G : SGraph S) (b : L → G.V) :
    Resp F.forget G b ≃ Σ v : G.V, Resp F G (fun o => Option.elim o v b) where
  toFun f := ⟨f.1 (F.label none), f.1, by
    rintro (_ | l)
    · rfl
    · exact f.2 l⟩
  invFun p := ⟨p.2.1, fun l => p.2.2 (some l)⟩
  left_inv f := rfl
  right_inv := by
    rintro ⟨v, g, hg⟩
    have h : g (F.label none) = v := hg none
    subst h
    rfl

theorem homLabelled_forget {L : Type} (F : LabelledPattern (Option L)) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F.forget G b = ∑ᶠ v : G.V, homLabelled F G (fun o => Option.elim o v b) := by
  classical
  rw [homLabelled_eq_finsum]
  simp_rw [homLabelled_eq_finsum]
  have := Fintype.ofFinite G.V
  have : ∀ v, Fintype (Resp F G (fun o => Option.elim o v b)) := fun v => Fintype.ofFinite _
  have := Fintype.ofFinite (Resp F.forget G b)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (forgetEquiv F G b) _ (fun p => mapValue F.toPattern G p.2.1)
    (fun f => rfl)).trans (Fintype.sum_sigma _)

/-! ### Fully labelled pattern graphs -/

theorem homLabelled_of_surjective {L : Type} (F : LabelledPattern L)
    (hs : Function.Surjective F.label) (G : SGraph S) (b : L → G.V) (f₀ : F.V → G.V)
    (h₀ : ∀ l, f₀ (F.label l) = b l) :
    homLabelled F G b = mapValue F.toPattern G f₀ := by
  rw [homLabelled_eq_finsum]
  have uniq : ∀ f : Resp F G b, f = ⟨f₀, h₀⟩ := fun f => Subtype.ext (funext fun v => by
    obtain ⟨l, rfl⟩ := hs v
    rw [f.2 l]
    exact (h₀ l).symm)
  rw [finsum_eq_single _ (⟨f₀, h₀⟩ : Resp F G b) fun f hf => absurd (uniq f) hf]

theorem homLabelled_of_forall_not {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) (h : ∀ f : F.V → G.V, ¬ ∀ l, f (F.label l) = b l) :
    homLabelled F G b = 0 := by
  rw [homLabelled_eq_finsum]
  have : IsEmpty (Resp F G b) := ⟨fun f => h f.1 f.2⟩
  exact finsum_of_isEmpty _

/-- The vertices of an atom pattern: the images `σ l` of the labels. -/
abbrev AtomV (C : Finset ℕ) (σ : ℕ → ℕ) : Type := Set.range fun l : C => σ l.1

/-- A fully labelled pattern graph whose vertices are the values `σ l` of the
labels `l ∈ C`, with edge multiset `E`. -/
def atomPattern (C : Finset ℕ) (σ : ℕ → ℕ) [Nonempty (AtomV C σ)]
    (E : Multiset (Sym2 (AtomV C σ))) : LabelledPattern C where
  V := AtomV C σ
  edges := E
  label l := ⟨σ l.1, l, rfl⟩

theorem atomPattern_surjective (C : Finset ℕ) (σ : ℕ → ℕ) [Nonempty (AtomV C σ)]
    (E : Multiset (Sym2 (AtomV C σ))) :
    Function.Surjective (atomPattern C σ E).label := by
  rintro ⟨n, l, rfl⟩
  exact ⟨l, rfl⟩

/-! ### Fixing the free variables -/

/-- `Option (C₀)` is `insert i C₀` for `i ∉ C₀`, with `none` standing for `i`. -/
def optEquiv {C₀ : Finset ℕ} {i : ℕ} (h : i ∉ C₀) :
    Option C₀ ≃ (insert i C₀ : Finset ℕ) where
  toFun o := match o with
    | none => ⟨i, Finset.mem_insert_self _ _⟩
    | some l => ⟨l.1, Finset.mem_insert_of_mem l.2⟩
  invFun x := if hx : x.1 = i then none else
    some ⟨x.1, (Finset.mem_insert.1 x.2).resolve_left hx⟩
  left_inv o := by
    cases o with
    | none => simp
    | some l =>
      have : l.1 ≠ i := fun e => h (e ▸ l.2)
      simp [this]
  right_inv x := by
    by_cases hx : x.1 = i
    · simp only [hx, dif_pos]
      exact Subtype.ext hx.symm
    · simp [hx]

/-- The induction over existential positive formulas: for every context `C` of
variables containing the free variables, the formula is an `ℕ`-linear
combination of `C`-labelled counts of `(k, q)`-constructible pattern
graphs. -/
theorem main {k : ℕ} {V : Finset ℕ} (hV : V.card ≤ k) :
    ∀ ψ : Formula, ψ.IsExistentialPositive → ψ.vars ⊆ V →
    ∀ C : Finset ℕ, ψ.freeVars ⊆ C → C ⊆ V → ∀ q, ψ.qr ≤ q →
    ∃ (ι : Type) (_ : Fintype ι) (F : ι → LabelledPattern C) (α : ι → ℕ),
      (∀ t, Constructible k q (F t)) ∧
      ∀ (G : SGraph S) (a : ℕ → G.V),
        ∑ t, α t • homLabelled (F t) G (fun l => a l.1) = ψ.eval G a := by
  intro ψ
  induction ψ with
  | rel i j =>
    intro _ _ C hC hCV q _
    have hi : i ∈ C := hC (by simp [Formula.freeVars])
    have hj : j ∈ C := hC (by simp [Formula.freeVars])
    have : Nonempty (AtomV C id) := ⟨⟨i, ⟨i, hi⟩, rfl⟩⟩
    refine ⟨Unit, inferInstance,
      fun _ => atomPattern C id {s(⟨i, ⟨i, hi⟩, rfl⟩, ⟨j, ⟨j, hj⟩, rfl⟩)},
      fun _ => 1, fun _ => ?_, fun G a => ?_⟩
    · exact Constructible.leaf _
        ((Fintype.card_coe C).trans_le ((Finset.card_le_card hCV).trans hV))
        (atomPattern_surjective _ _ _)
    · rw [Fintype.sum_unique, one_smul]
      refine (homLabelled_of_surjective _ (atomPattern_surjective _ _ _) G _ (fun v => a v.1)
          (fun l => rfl)).trans ?_
      simp [mapValue, atomPattern, Formula.eval, SGraph.weight]
  | eq i j =>
    intro _ _ C hC hCV q _
    have hi : i ∈ C := hC (by simp [Formula.freeVars])
    have hj : j ∈ C := hC (by simp [Formula.freeVars])
    let σ : ℕ → ℕ := fun n => if n = i then j else n
    have : Nonempty (AtomV C σ) := ⟨⟨σ i, ⟨i, hi⟩, rfl⟩⟩
    refine ⟨Unit, inferInstance, fun _ => atomPattern C σ 0,
      fun _ => 1, fun _ => ?_, fun G a => ?_⟩
    · exact Constructible.leaf _
        ((Fintype.card_coe C).trans_le ((Finset.card_le_card hCV).trans hV))
        (atomPattern_surjective _ _ _)
    · rw [Fintype.sum_unique, one_smul]
      by_cases hij : a i = a j
      · rw [homLabelled_of_surjective _ (atomPattern_surjective _ _ _) G _ (fun v => a v.1)]
        · simp [mapValue, atomPattern, Formula.eval, hij]
        · intro l
          show a (σ l.1) = a l.1
          by_cases hl : l.1 = i
          · simp [σ, hl, hij]
          · simp [σ, hl]
      · rw [homLabelled_of_forall_not]
        · simp [Formula.eval, hij]
        · intro f hf
          apply hij
          rw [← hf ⟨i, hi⟩, ← hf ⟨j, hj⟩]
          congr 1
          apply Subtype.ext
          simp [atomPattern, σ]
  | ne i j => intro hψ; exact hψ.elim
  | all i ψ' _ => intro hψ; exact hψ.elim
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro hψ hvars C hC hCV q hq
    simp only [Formula.vars, Finset.union_subset_iff] at hvars
    simp only [Formula.freeVars, Finset.union_subset_iff] at hC
    simp only [Formula.qr, max_le_iff] at hq
    obtain ⟨ι₁, _, F₁, α₁, hF₁, he₁⟩ := ih₁ hψ.1 hvars.1 C hC.1 hCV q hq.1
    obtain ⟨ι₂, _, F₂, α₂, hF₂, he₂⟩ := ih₂ hψ.2 hvars.2 C hC.2 hCV q hq.2
    refine ⟨ι₁ × ι₂, inferInstance, fun t => (F₁ t.1).glue (F₂ t.2),
      fun t => α₁ t.1 * α₂ t.2, fun t => Constructible.glue (hF₁ _) (hF₂ _), fun G a => ?_⟩
    show _ = Formula.eval G φ₁ a * Formula.eval G φ₂ a
    rw [← he₁, ← he₂]
    simp only [← Lax382186.GluingProducts.homLabelled_glue, Fintype.sum_prod_type,
      Finset.sum_mul_sum, nsmul_eq_mul, Nat.cast_mul]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro hψ hvars C hC hCV q hq
    simp only [Formula.vars, Finset.union_subset_iff] at hvars
    simp only [Formula.freeVars, Finset.union_subset_iff] at hC
    simp only [Formula.qr, max_le_iff] at hq
    obtain ⟨ι₁, _, F₁, α₁, hF₁, he₁⟩ := ih₁ hψ.1 hvars.1 C hC.1 hCV q hq.1
    obtain ⟨ι₂, _, F₂, α₂, hF₂, he₂⟩ := ih₂ hψ.2 hvars.2 C hC.2 hCV q hq.2
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim F₁ F₂, Sum.elim α₁ α₂, ?_, fun G a => ?_⟩
    · rintro (t | t)
      · exact hF₁ t
      · exact hF₂ t
    · show _ = Formula.eval G φ₁ a + Formula.eval G φ₂ a
      rw [← he₁, ← he₂, Fintype.sum_sum_type]
      rfl
  | ex i ψ' ih =>
    intro hψ hvars C hC hCV q hq
    simp only [Formula.vars, Finset.insert_subset_iff] at hvars
    simp only [Formula.freeVars] at hC
    simp only [Formula.qr] at hq
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hi0 : i ∉ C.erase i := Finset.notMem_erase i C
    have hD : ψ'.freeVars ⊆ insert i (C.erase i) := by
      intro x hx
      by_cases hxi : x = i
      · rw [hxi]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_erase.2 ⟨hxi, hC (Finset.mem_erase.2 ⟨hxi, hx⟩)⟩)
    have hDV : insert i (C.erase i) ⊆ V :=
      Finset.insert_subset hvars.1 ((Finset.erase_subset i C).trans hCV)
    obtain ⟨ι, _, F, α, hF, he⟩ := ih hψ hvars.2 _ hD hDV q' (by omega)
    let σ := optEquiv hi0
    refine ⟨ι, inferInstance, fun t => ext (B := C) (relabel (F t) σ).forget, α,
      fun t => ?_, fun G a => ?_⟩
    · refine constructible_ext (Finset.erase_subset i C)
        ((Finset.card_le_card hCV).trans hV) (Constructible.forget ?_)
      refine constructible_relabel σ ?_ (hF t)
      rw [Fintype.card_congr σ, Fintype.card_coe]
      exact (Finset.card_le_card hDV).trans hV
    · show _ = ∑ᶠ v : G.V, Formula.eval G ψ' (Function.update a i v)
      have key : ∀ v : G.V, (fun o : Option (C.erase i) => Option.elim o v (fun l => a l.1)) =
          (fun l : (insert i (C.erase i) : Finset ℕ) => Function.update a i v l.1) ∘ σ := by
        intro v
        funext o
        cases o with
        | none => simp [σ, optEquiv]
        | some l =>
          have : l.1 ≠ i := fun e => hi0 (by have := l.2; rw [e] at this; exact this)
          simp [σ, optEquiv, this]
      simp_rw [homLabelled_ext (Finset.erase_subset i C), homLabelled_forget, key,
        homLabelled_relabel, ← he]
      have := Fintype.ofFinite G.V
      simp_rw [finsum_eq_sum_of_fintype, Finset.smul_sum]
      exact Finset.sum_comm

theorem homLabelled_empty (F : LabelledPattern (∅ : Finset ℕ)) (G : SGraph S)
    (b : (∅ : Finset ℕ) → G.V) : homLabelled F G b = hom F.toPattern G := by
  unfold homLabelled hom
  refine finsum_congr fun f => ?_
  have h : (∀ l : (∅ : Finset ℕ), f (F.label l) = b l) = True :=
    propext (iff_true_intro fun l => absurd l.2 (Finset.notMem_empty _))
  rw [h, finsum_true]

/--
---
conclusion: Lax382186.ExistentialPositiveToHomCounts.exists_linear_combination
---
Induction over the formula, labelling the patterns of each subformula by a
context of variables containing its free ones (atoms are fully labelled
leaves, `∨` is a sum, `∧` a gluing product by Lemma 2.6, and `∃xᵢ` relabels,
removes the label `xᵢ` and re-extends to the context); for the sentence the
context is empty.
-/
theorem exists_linear_combination {S : Type} [CommSemiring S] (k q : ℕ) (φ : Formula)
    (hφ : φ.IsExistentialPositive) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k)
    (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℕ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, ∑ i, α i • hom (F i) G = φ.value G := by
  obtain ⟨ι, _, F, α, hF, he⟩ := main (S := S) hk φ hφ subset_rfl ∅
    (by rw [hs]) (Finset.empty_subset _) q hq
  let e := Fintype.equivFin ι
  let e0 : Empty ≃ (∅ : Finset ℕ) :=
    { toFun := Empty.elim
      invFun := fun l => absurd l.2 (Finset.notMem_empty _)
      left_inv := fun x => x.elim
      right_inv := fun l => absurd l.2 (Finset.notMem_empty _) }
  refine ⟨Fintype.card ι, fun t => (F (e.symm t)).toPattern, fun t => α (e.symm t),
    fun t => ?_, fun G => ?_⟩
  · have := constructible_relabel (k := k) e0 (by simp) (hF (e.symm t))
    have heq : (F (e.symm t)).toPattern.unlabelled = relabel (F (e.symm t)) e0 := by
      unfold Pattern.unlabelled relabel
      congr 1
      funext x
      exact x.elim
    show Constructible k q _
    rw [heq]
    exact this
  · rw [Formula.value, ← he G (fun _ => Classical.arbitrary G.V)]
    rw [← Equiv.sum_comp e.symm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [homLabelled_empty]

end Lax382186Proofs.ExistentialPositiveToHomCounts
