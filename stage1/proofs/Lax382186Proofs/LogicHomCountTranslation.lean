import Lax382186.LogicHomCountTranslation
import Lax382186.HomCountsAsFormulas
import Lax382186.ExistentialPositiveToHomCounts
import Lax382186.ExistentialToHomCounts
import Lax382186.FullLogicToHomCounts
import Lax382186.ConstructibleWidthDepth

namespace Lax382186Proofs.LogicHomCountTranslation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.SemiringProperties Lax382186.ConstructionTrees

/-! ### Raising the quantifier rank of a primitive positive formula -/

/-- The value of a formula only depends on the assignment to its variables. -/
theorem eval_congr {S : Type} [CommSemiring S] (G : SGraph S) :
    ∀ (φ : Formula) (a b : ℕ → G.V), (∀ x ∈ φ.vars, a x = b x) →
      φ.eval G a = φ.eval G b
  | .rel i j, a, b, h => by
    simp only [Formula.eval, h i (by simp [Formula.vars]), h j (by simp [Formula.vars])]
  | .eq i j, a, b, h => by
    simp only [Formula.eval]
    rw [h i (by simp [Formula.vars]), h j (by simp [Formula.vars])]
  | .ne i j, a, b, h => by
    simp only [Formula.eval]
    rw [h i (by simp [Formula.vars]), h j (by simp [Formula.vars])]
  | .and φ ψ, a, b, h => by
    simp only [Formula.eval]
    rw [eval_congr G φ a b (fun x hx => h x (by simp [Formula.vars, hx])),
      eval_congr G ψ a b (fun x hx => h x (by simp [Formula.vars, hx]))]
  | .or φ ψ, a, b, h => by
    simp only [Formula.eval]
    rw [eval_congr G φ a b (fun x hx => h x (by simp [Formula.vars, hx])),
      eval_congr G ψ a b (fun x hx => h x (by simp [Formula.vars, hx]))]
  | .ex i φ, a, b, h => by
    simp only [Formula.eval]
    congr 1; funext v
    apply eval_congr G φ
    intro x hx
    by_cases hxi : x = i
    · subst hxi; simp
    · simp only [Function.update_of_ne hxi]
      exact h x (by simp [Formula.vars, hx])
  | .all i φ, a, b, h => by
    simp only [Formula.eval]
    congr 1; funext v
    apply eval_congr G φ
    intro x hx
    by_cases hxi : x = i
    · subst hxi; simp
    · simp only [Function.update_of_ne hxi]
      exact h x (by simp [Formula.vars, hx])

/-- A variable different from `i` and from all variables of `φ`. -/
def fresh (i : ℕ) (φ : Formula) : ℕ := (insert i φ.vars).sup id + 1

theorem fresh_ne (i : ℕ) (φ : Formula) : fresh i φ ≠ i := by
  have : i ≤ (insert i φ.vars).sup id :=
    Finset.le_sup (f := id) (Finset.mem_insert_self i φ.vars)
  unfold fresh; omega

theorem fresh_not_mem (i : ℕ) (φ : Formula) : fresh i φ ∉ φ.vars := by
  intro h
  have : fresh i φ ≤ (insert i φ.vars).sup id :=
    Finset.le_sup (f := id) (Finset.mem_insert_of_mem h)
  unfold fresh at this; omega

/-- Raise the quantifier rank by one without changing the value: the
outermost quantifier `∃ xᵢ χ` on a path of maximal nesting is replaced by
`∃ xᵢ ∃ xⱼ (xᵢ = xⱼ ∧ χ)` for a fresh variable `xⱼ`. -/
def raise : Formula → Formula
  | .and φ ψ => if ψ.qr ≤ φ.qr then .and (raise φ) ψ else .and φ (raise ψ)
  | .ex i χ => .ex i (.ex (fresh i χ) (.and (.eq i (fresh i χ)) χ))
  | φ => φ

theorem eval_raise {S : Type} [CommSemiring S] (G : SGraph S) :
    ∀ (φ : Formula) (a : ℕ → G.V), (raise φ).eval G a = φ.eval G a
  | .rel _ _, _ | .eq _ _, _ | .ne _ _, _ | .or _ _, _ | .all _ _, _ => rfl
  | .and φ ψ, a => by
    unfold raise
    split_ifs
    · simp only [Formula.eval, eval_raise G φ a]
    · simp only [Formula.eval, eval_raise G ψ a]
  | .ex i χ, a => by
    classical
    let _ : Fintype G.V := Fintype.ofFinite _
    simp only [raise, Formula.eval]
    congr 1; funext v
    have hji : fresh i χ ≠ i := fresh_ne i χ
    have key : ∀ w : G.V,
        Formula.eval G χ (Function.update (Function.update a i v) (fresh i χ) w) =
          Formula.eval G χ (Function.update a i v) := by
      intro w
      apply eval_congr G χ
      intro x hx
      have : x ≠ fresh i χ := fun h => fresh_not_mem i χ (h ▸ hx)
      simp [Function.update_of_ne this]
    simp only [key, Function.update_self, Function.update_of_ne hji.symm]
    rw [finsum_eq_sum_of_fintype]
    convert Finset.sum_ite_eq Finset.univ v
      (fun _ => Formula.eval G χ (Function.update a i v)) using 1
    · apply Finset.sum_congr rfl
      intro w _
      split_ifs <;> simp
    · simp

theorem raise_spec :
    ∀ φ : Formula, φ.IsPrimitivePositive → 1 ≤ φ.qr →
      (raise φ).IsPrimitivePositive ∧ (raise φ).freeVars = φ.freeVars ∧
        (raise φ).qr = φ.qr + 1
  | .rel _ _, _, h | .eq _ _, _, h => by simp [Formula.qr] at h
  | .ne _ _, hp, _ | .or _ _, hp, _ | .all _ _, hp, _ => hp.elim
  | .and φ ψ, hp, h => by
    unfold raise
    split_ifs with hle
    · have h1 : 1 ≤ φ.qr := by simp only [Formula.qr] at h; omega
      obtain ⟨p, f, q⟩ := raise_spec φ hp.1 h1
      refine ⟨⟨p, hp.2⟩, ?_, ?_⟩
      · simp [Formula.freeVars, f]
      · simp only [Formula.qr, q]; omega
    · have h1 : 1 ≤ ψ.qr := by simp only [Formula.qr] at h; omega
      obtain ⟨p, f, q⟩ := raise_spec ψ hp.2 h1
      refine ⟨⟨hp.1, p⟩, ?_, ?_⟩
      · simp [Formula.freeVars, f]
      · simp only [Formula.qr, q]; omega
  | .ex i χ, hp, _ => by
    refine ⟨⟨trivial, hp⟩, ?_, ?_⟩
    · have hji : fresh i χ ≠ i := fresh_ne i χ
      have hj : fresh i χ ∉ χ.freeVars := by
        intro h
        exact fresh_not_mem i χ (freeVars_subset_vars χ h)
      ext x
      simp only [raise, Formula.freeVars, Finset.mem_erase, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hxi, hxj, (rfl | rfl) | hx⟩
        · exact absurd rfl hxi
        · exact absurd rfl hxj
        · exact ⟨hxi, hx⟩
      · rintro ⟨hxi, hx⟩
        exact ⟨hxi, fun h => hj (h ▸ hx), Or.inr hx⟩
    · simp [raise, Formula.qr]
where
  freeVars_subset_vars : ∀ φ : Formula, φ.freeVars ⊆ φ.vars
    | .rel _ _ | .eq _ _ | .ne _ _ => le_refl _
    | .and φ ψ | .or φ ψ => Finset.union_subset_union
        (freeVars_subset_vars φ) (freeVars_subset_vars ψ)
    | .ex _ φ | .all _ φ => (Finset.erase_subset _ _).trans
        ((freeVars_subset_vars φ).trans (Finset.subset_insert _ _))

theorem raise_iterate_spec (d : ℕ) :
    ∀ φ : Formula, φ.IsPrimitivePositive → 1 ≤ φ.qr →
      (raise^[d] φ).IsPrimitivePositive ∧ (raise^[d] φ).freeVars = φ.freeVars ∧
        (raise^[d] φ).qr = φ.qr + d := by
  induction d with
  | zero => intro φ hp _; exact ⟨hp, rfl, rfl⟩
  | succ d ih =>
    intro φ hp h1
    obtain ⟨p, f, q⟩ := raise_spec φ hp h1
    obtain ⟨p', f', q'⟩ := ih (raise φ) p (by omega)
    rw [Function.iterate_succ_apply]
    exact ⟨p', f'.trans f, by omega⟩

theorem eval_raise_iterate {S : Type} [CommSemiring S] (G : SGraph S) (d : ℕ) :
    ∀ (φ : Formula) (a : ℕ → G.V), (raise^[d] φ).eval G a = φ.eval G a := by
  induction d with
  | zero => intro φ a; rfl
  | succ d ih => intro φ a; rw [Function.iterate_succ_apply, ih, eval_raise]

/-- A quantifier-free formula has a free variable. -/
theorem freeVars_nonempty_of_qr_eq_zero :
    ∀ φ : Formula, φ.qr = 0 → φ.freeVars.Nonempty
  | .rel i j, _ | .eq i j, _ | .ne i j, _ => ⟨i, by simp [Formula.freeVars]⟩
  | .and φ ψ, h | .or φ ψ, h => by
    have : φ.qr = 0 := by simp only [Formula.qr] at h; omega
    obtain ⟨x, hx⟩ := freeVars_nonempty_of_qr_eq_zero φ this
    exact ⟨x, by simp [Formula.freeVars, hx]⟩
  | .ex _ _, h | .all _ _, h => by simp [Formula.qr] at h

/-- Every sentence contains a quantifier. -/
theorem one_le_qr {φ : Formula} (hs : φ.IsSentence) : 1 ≤ φ.qr := by
  by_contra h
  obtain ⟨x, hx⟩ := freeVars_nonempty_of_qr_eq_zero φ (by omega)
  simp [Formula.IsSentence] at hs
  simp [hs] at hx

/-! ### The four items -/

/--
---
conclusion: Lax382186.LogicHomCountTranslation.homCount_formulas
---
The first sentence is Lemma 4.2; Lemma 4.3 gives a sentence of quantifier
rank at most `td(F)`, which is padded to rank exactly `td(F)` by inserting
value-preserving quantifiers `∃ xⱼ (xᵢ = xⱼ ∧ …)`.
-/
theorem homCount_formulas {S : Type} [CommSemiring S] (F : Pattern) :
    (∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.vars.card ≤ F.tw + 1 ∧
      ∀ G : SGraph S, φ.value G = hom F G) ∧
    (∃ ψ : Formula, ψ.IsPrimitivePositive ∧ ψ.IsSentence ∧ ψ.qr = F.td ∧
      ∀ G : SGraph S, ψ.value G = hom F G) := by
  refine ⟨Lax382186.HomCountsAsFormulas.exists_pp_vars_le_tw F, ?_⟩
  obtain ⟨ψ, hp, hs, hq, hv⟩ :=
    Lax382186.HomCountsAsFormulas.exists_pp_qr_le_td (S := S) F
  obtain ⟨p, f, q⟩ := raise_iterate_spec (F.td - ψ.qr) ψ hp (one_le_qr hs)
  refine ⟨raise^[F.td - ψ.qr] ψ, p, ?_, by omega, ?_⟩
  · unfold Formula.IsSentence at hs ⊢; rw [f, hs]
  · intro G
    rw [← hv G]
    exact eval_raise_iterate G _ ψ _

/--
---
conclusion: Lax382186.LogicHomCountTranslation.existentialPositive
---
Lemma 4.4 gives patterns in `T^{k+1}_q`, which have treewidth at most `k`
and treedepth at most `q`.
-/
theorem existentialPositive {S : Type} [CommSemiring S] (k q : ℕ) (φ : Formula)
    (hφ : φ.IsExistentialPositive)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℕ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, ∑ i, α i • hom (F i) G = φ.value G := by
  obtain ⟨m, F, α, hF, hv⟩ :=
    Lax382186.ExistentialPositiveToHomCounts.exists_linear_combination (S := S)
      (k + 1) q φ hφ hs hk hq
  refine ⟨m, F, α, fun i => ?_, hv⟩
  have := Lax382186.ConstructibleWidthDepth.tw_le_and_td_le (k + 1) q (F i) (hF i)
  exact ⟨by simpa using this.1, this.2⟩

/--
---
conclusion: Lax382186.LogicHomCountTranslation.existential
---
Lemma 4.5 gives patterns in `T^{k+1}_q`, which have treewidth at most `k`
and treedepth at most `q` (the trivial semiring is handled directly).
-/
theorem existential {S : Type} [CommSemiring S] (hS : Cancellative S) {R : Type}
    [CommRing R] (ι : S →+* R)
    (hι : Function.Injective ι) (k q : ℕ) (φ : Formula) (hφ : φ.IsExistential)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℤ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, ∑ i, α i • ι (hom (F i) G) = ι (φ.value G) := by
  rcases subsingleton_or_nontrivial S with hS1 | hS1
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun G => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, Subsingleton.elim (φ.value G) 0, map_zero]
  obtain ⟨m, F, α, hF, hv⟩ :=
    Lax382186.ExistentialToHomCounts.exists_linear_combination hS ι hι
      (k + 1) q φ hφ hs hk hq
  refine ⟨m, F, α, fun i => ?_, hv⟩
  have := Lax382186.ConstructibleWidthDepth.tw_le_and_td_le (k + 1) q (F i) (hF i)
  exact ⟨by simpa using this.1, this.2⟩

/--
---
conclusion: Lax382186.LogicHomCountTranslation.full
---
Lemma 4.7 gives patterns in `T^{k+1}_q`, which have treewidth at most `k`
and treedepth at most `q` (the trivial semiring is handled directly).
-/
theorem full {S : Type} [CommSemiring S] (hc : Cancellative S) (ht : TorsionFree S)
    {A : Type} [CommRing A]
    [Algebra ℚ A] (ι : S →+* A) (hι : Function.Injective ι) (k q : ℕ) (φ : Formula)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) (n : ℕ) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℚ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, Nat.card G.V = n →
        ∑ i, α i • ι (hom (F i) G) = ι (φ.value G) := by
  rcases subsingleton_or_nontrivial S with hS1 | hS1
  · refine ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun G _ => ?_⟩
    rw [Finset.univ_eq_empty, Finset.sum_empty, Subsingleton.elim (φ.value G) 0, map_zero]
  obtain ⟨m, F, α, hF, hv⟩ :=
    Lax382186.FullLogicToHomCounts.exists_linear_combination hc ht ι hι
      (k + 1) q n φ hs hk hq
  refine ⟨m, F, α, fun i => ?_, hv⟩
  have := Lax382186.ConstructibleWidthDepth.tw_le_and_td_le (k + 1) q (F i) (hF i)
  exact ⟨by simpa using this.1, this.2⟩

end Lax382186Proofs.LogicHomCountTranslation
