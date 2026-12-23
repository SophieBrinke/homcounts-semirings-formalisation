import Lax382186.InterpretationsIsomorphism
import Lax382186.TwoElementWitness
import Lax382186.LogicHomCountTranslation
import Lax382186.EmbeddingCharacterisations
import Lax382186.ConnectedPatterns
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic

/-! Proof of Theorem D.3: first-order equivalence versus isomorphism of semiring
interpretations. -/

namespace Lax382186Proofs.InterpretationsIsomorphism

open Lax382186 Lax382186.Interpretations Lax382186.SemiringProperties
  Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

attribute [local instance] Vocabulary.fintype

variable {S : Type} [CommSemiring S] {τ : Vocabulary}

/-! ### Invariance under isomorphism -/

/-- `eval` only depends on the values of the free variables. -/
theorem eval_congr (I : Interpretation S τ) (φ : Formula τ) :
    ∀ a b : ℕ → I.A, (∀ i ∈ φ.freeVars, a i = b i) → φ.eval I a = φ.eval I b := by
  induction φ with
  | lit s R xs =>
    intro a b h
    have : a ∘ xs = b ∘ xs := funext fun k => h (xs k) (by simp [Formula.freeVars])
    simp only [Formula.eval, this]
  | eq i j =>
    intro a b h
    have hi : a i = b i := h i (by simp [Formula.freeVars])
    have hj : a j = b j := h j (by simp [Formula.freeVars])
    simp only [Formula.eval]
    classical
    exact if_congr (by rw [hi, hj]) rfl rfl
  | ne i j =>
    intro a b h
    have hi : a i = b i := h i (by simp [Formula.freeVars])
    have hj : a j = b j := h j (by simp [Formula.freeVars])
    simp only [Formula.eval]
    classical
    exact if_congr (by rw [hi, hj]) rfl rfl
  | and φ ψ ihφ ihψ =>
    intro a b h
    simp only [Formula.eval]
    rw [ihφ a b fun i hi => h i (by simp [Formula.freeVars, hi]),
      ihψ a b fun i hi => h i (by simp [Formula.freeVars, hi])]
  | or φ ψ ihφ ihψ =>
    intro a b h
    simp only [Formula.eval]
    rw [ihφ a b fun i hi => h i (by simp [Formula.freeVars, hi]),
      ihψ a b fun i hi => h i (by simp [Formula.freeVars, hi])]
  | ex i φ ih =>
    intro a b h
    simp only [Formula.eval]
    refine finsum_congr fun v => ih _ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      exact h j (by simp [Formula.freeVars, hji, hj])
  | all i φ ih =>
    intro a b h
    simp only [Formula.eval]
    refine finprod_congr fun v => ih _ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      exact h j (by simp [Formula.freeVars, hji, hj])

theorem value_eq_eval {I : Interpretation S τ} {φ : Formula τ} (hφ : φ.IsSentence)
    (a : ℕ → I.A) : φ.value I = φ.eval I a :=
  eval_congr I φ _ _ fun i hi => by simp [Formula.IsSentence] at hφ; simp [hφ] at hi

/-- Evaluation commutes with an isomorphism. -/
theorem eval_comp_equiv {I J : Interpretation S τ} (g : I.A ≃ J.A)
    (hg : ∀ L : Literal τ I.A, J.π ⟨L.sign, L.rel, g ∘ L.args⟩ = I.π L) (φ : Formula τ) :
    ∀ a : ℕ → I.A, φ.eval J (g ∘ a) = φ.eval I a := by
  induction φ with
  | lit s R xs => intro a; exact hg ⟨s, R, a ∘ xs⟩
  | eq i j =>
    intro a; simp only [Formula.eval, Function.comp_apply]
    split_ifs <;> simp_all [g.injective.eq_iff]
  | ne i j =>
    intro a; simp only [Formula.eval, Function.comp_apply]
    split_ifs <;> simp_all [g.injective.eq_iff]
  | and φ ψ ihφ ihψ => intro a; simp only [Formula.eval, ihφ, ihψ]
  | or φ ψ ihφ ihψ => intro a; simp only [Formula.eval, ihφ, ihψ]
  | ex i φ ih =>
    intro a
    simp only [Formula.eval]
    rw [← finsum_comp_equiv g]
    refine finsum_congr fun v => ?_
    classical
    rw [← ih, Function.comp_update]
  | all i φ ih =>
    intro a
    simp only [Formula.eval]
    rw [← finprod_comp_equiv g]
    refine finprod_congr fun v => ?_
    classical
    rw [← ih, Function.comp_update]

/-- Isomorphic interpretations are equivalent. -/
theorem equivalent_of_isomorphic {I J : Interpretation S τ} (h : I.Isomorphic J) :
    Equivalent I J := by
  obtain ⟨g, hg⟩ := h
  intro φ hφ
  rw [value_eq_eval hφ (fun _ => Classical.arbitrary I.A),
    value_eq_eval hφ (g ∘ fun _ => Classical.arbitrary I.A), eval_comp_equiv g hg]

/-! ### Building formulas -/

namespace F

/-- Disjunction of a list of formulas (the empty disjunction is `x₀ ≠ x₀`). -/
def disjL : List (Formula τ) → Formula τ
  | [] => .ne 0 0
  | φ :: l => .or φ (disjL l)

/-- Conjunction of a list of formulas (the empty conjunction is `x₀ = x₀`). -/
def conjL : List (Formula τ) → Formula τ
  | [] => .eq 0 0
  | φ :: l => .and φ (conjL l)

/-- `∃ x₀ … ∃ x_{m-1} φ`. -/
def exs : ℕ → Formula τ → Formula τ
  | 0, φ => φ
  | m + 1, φ => exs m (.ex m φ)

theorem eval_disjL (I : Interpretation S τ) (a : ℕ → I.A) :
    ∀ l : List (Formula τ), (disjL l).eval I a = (l.map fun φ => φ.eval I a).sum
  | [] => by simp [disjL, Formula.eval]
  | φ :: l => by simp [disjL, Formula.eval, eval_disjL I a l]

theorem eval_conjL (I : Interpretation S τ) (a : ℕ → I.A) :
    ∀ l : List (Formula τ), (conjL l).eval I a = (l.map fun φ => φ.eval I a).prod
  | [] => by simp [conjL, Formula.eval]
  | φ :: l => by simp [conjL, Formula.eval, eval_conjL I a l]

/-- Extend an assignment by the values of `v` on `x₀, …, x_{m-1}`. -/
def ext {V : Type} {m : ℕ} (v : Fin m → V) (a : ℕ → V) : ℕ → V :=
  fun i => if h : i < m then v ⟨i, h⟩ else a i

theorem update_ext {V : Type} {m : ℕ} (v : Fin m → V) (a : ℕ → V) (u : V) :
    Function.update (ext v a) m u = ext (Fin.snoc v u : Fin (m + 1) → V) a := by
  funext i
  by_cases him : i = m
  · subst him; simp [ext, Fin.snoc]
  · rw [Function.update_of_ne him]
    by_cases hi : i < m
    · simp [ext, hi, Fin.snoc, show i < m + 1 by omega]
    · simp [ext, hi, show ¬ i < m + 1 by omega]

theorem eval_exs (I : Interpretation S τ) [Fintype I.A] :
    ∀ (m : ℕ) (φ : Formula τ) (a : ℕ → I.A),
      (exs m φ).eval I a = ∑ v : Fin m → I.A, φ.eval I (ext v a)
  | 0, φ, a => by
    simp only [exs, Fintype.sum_unique]
    congr 1
  | m + 1, φ, a => by
    rw [exs, eval_exs I m]
    simp only [Formula.eval, finsum_eq_sum_of_fintype, update_ext]
    rw [← (Fin.snocEquiv fun _ => I.A).sum_comp, Fintype.sum_prod_type_right]
    rfl

theorem mem_freeVars_exs : ∀ (m : ℕ) (φ : Formula τ) (x : ℕ),
    x ∈ (exs m φ).freeVars → x ∈ φ.freeVars ∧ m ≤ x
  | 0, φ, x, h => ⟨h, Nat.zero_le _⟩
  | m + 1, φ, x, h => by
    obtain ⟨h1, h2⟩ := mem_freeVars_exs m _ x h
    simp only [Formula.freeVars, Finset.mem_erase] at h1
    exact ⟨h1.2, by omega⟩

/-- All free variables are below `n`. -/
def Bounded (n : ℕ) (φ : Formula τ) : Prop := ∀ x ∈ φ.freeVars, x < n

theorem bounded_disjL {n : ℕ} (hn : 0 < n) :
    ∀ l : List (Formula τ), (∀ φ ∈ l, Bounded n φ) → Bounded n (disjL l)
  | [], _ => by intro x hx; simp [disjL, Formula.freeVars] at hx; omega
  | φ :: l, h => by
    intro x hx
    simp only [disjL, Formula.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h φ (List.mem_cons_self) x hx
    · exact bounded_disjL hn l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)) x hx

theorem bounded_conjL {n : ℕ} (hn : 0 < n) :
    ∀ l : List (Formula τ), (∀ φ ∈ l, Bounded n φ) → Bounded n (conjL l)
  | [], _ => by intro x hx; simp [conjL, Formula.freeVars] at hx; omega
  | φ :: l, h => by
    intro x hx
    simp only [conjL, Formula.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h φ (List.mem_cons_self) x hx
    · exact bounded_conjL hn l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)) x hx

end F

open F

section Formulas

variable (τ) (n : ℕ)

/-- Literal shapes over the variables `x₀, …, x_{n-1}`: a sign, a relation symbol and a tuple
of variable indices. -/
abbrev Shape : Type := Bool × Σ R : τ.Sym, (Fin (τ.arity R) → Fin n)

variable (c : Shape τ n → ℕ)

/-- `θ(x̄) = ⋁_ℓ ⋁_{c(ℓ) copies} ℓ(x̄)` over all literal shapes `ℓ`, whose value is
`∑ c(ℓ) • π(ℓ(x̄))`. -/
noncomputable def theta : Formula τ :=
  disjL ((Finset.univ : Finset (Shape τ n)).toList.map fun p =>
    disjL (List.replicate (c p) (.lit p.1 p.2.1 fun k => (p.2.2 k : ℕ))))

/-- `⋀_{i ≠ j} xᵢ ≠ xⱼ`. -/
noncomputable def distinct : Formula τ :=
  conjL ((Finset.univ : Finset (Fin n × Fin n)).toList.map fun p =>
    if p.1 = p.2 then .eq 0 0 else .ne p.1 p.2)

/-- `ψ_e = ∃ x₀ … x_{n-1} (⋀_{i ≠ j} xᵢ ≠ xⱼ ∧ θ^e)`. -/
noncomputable def psi (e : ℕ) : Formula τ :=
  exs n (.and (distinct τ n) (conjL (List.replicate e (theta τ n c))))

theorem psi_isSentence (hn : 0 < n) (e : ℕ) : (psi τ n c e).IsSentence := by
  have hb : Bounded n (.and (distinct τ n) (conjL (List.replicate e (theta τ n c)))) := by
    have ht : Bounded n (theta τ n c) := by
      refine bounded_disjL hn _ fun φ hφ => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hφ
      refine bounded_disjL hn _ fun ψ hψ => ?_
      rw [(List.mem_replicate.1 hψ).2]
      intro x hx
      simp only [Formula.freeVars, Finset.mem_image, Finset.mem_univ, true_and] at hx
      obtain ⟨k, rfl⟩ := hx
      exact Fin.is_lt _
    have hd : Bounded n (distinct τ n) := by
      refine bounded_conjL hn _ fun φ hφ => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hφ
      intro x hx
      split_ifs at hx
      · simp [Formula.freeVars] at hx; omega
      · simp only [Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Fin.is_lt _
    have hc : Bounded n (conjL (List.replicate e (theta τ n c))) :=
      bounded_conjL hn _ fun φ hφ => (List.mem_replicate.1 hφ).2 ▸ ht
    intro x hx
    simp only [Formula.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact hd x hx
    · exact hc x hx
  unfold Formula.IsSentence
  ext x
  simp only [Finset.notMem_empty, iff_false]
  intro hx
  obtain ⟨h1, h2⟩ := mem_freeVars_exs n _ x hx
  exact absurd (hb x h1) (by omega)

variable {τ}

/-- The value of `θ` under `v`. -/
noncomputable def thetaVal (I : Interpretation S τ) (v : Fin n → I.A) : S :=
  ∑ p : Shape τ n, c p • I.π ⟨p.1, p.2.1, v ∘ p.2.2⟩

theorem eval_theta (I : Interpretation S τ) (v : Fin n → I.A) (a : ℕ → I.A) :
    (theta τ n c).eval I (ext v a) = thetaVal n c I v := by
  rw [theta, eval_disjL, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, eval_disjL, List.map_replicate, List.sum_replicate]
  simp [Formula.eval, ext, Function.comp_def]

open Classical in
theorem eval_distinct (I : Interpretation S τ) (v : Fin n → I.A) (a : ℕ → I.A) :
    (distinct τ n).eval I (ext v a) = if Function.Injective v then 1 else 0 := by
  classical
  rw [distinct, eval_conjL, List.map_map, Finset.prod_map_toList]
  have hp : ∀ p : Fin n × Fin n, ((fun φ => φ.eval I (ext v a)) ∘
      fun p : Fin n × Fin n => if p.1 = p.2 then Formula.eq (τ := τ) 0 0
        else Formula.ne p.1 p.2) p =
      if p.1 ≠ p.2 ∧ v p.1 = v p.2 then 0 else 1 := by
    intro p
    by_cases h : p.1 = p.2
    · simp [h, Formula.eval]
    · simp [h, Formula.eval, ext]
  rw [Finset.prod_congr rfl fun p _ => hp p]
  split_ifs with hinj
  · refine Finset.prod_eq_one fun p _ => ?_
    rw [if_neg]
    rintro ⟨hne, heq⟩
    exact hne (hinj heq)
  · simp only [Function.Injective, not_forall] at hinj
    obtain ⟨i, j, hij, hne⟩ := hinj
    refine Finset.prod_eq_zero (Finset.mem_univ (i, j)) ?_
    rw [if_pos ⟨hne, hij⟩]

/-- The multiset of values of `θ` over all enumerations of the universe. -/
noncomputable def thetaMultiset (I : Interpretation S τ) : Multiset S :=
  letI := Fintype.ofFinite I.A
  letI := Classical.decPred (fun v : Fin n → I.A => Function.Injective v)
  ((Finset.univ.filter fun v : Fin n → I.A => Function.Injective v).val.map
    (thetaVal n c I))

theorem value_psi (I : Interpretation S τ) (e : ℕ) :
    (psi τ n c e).value I = ((thetaMultiset n c I).map (· ^ e)).sum := by
  classical
  let := Fintype.ofFinite I.A
  unfold Formula.value psi thetaMultiset
  rw [eval_exs]
  simp only [Formula.eval, eval_distinct, eval_conjL, List.map_replicate, List.prod_replicate,
    eval_theta, Multiset.map_map, Function.comp_def]
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Function.Injective v <;> simp [h]

end Formulas

/-- `∃ x₀ (x₀ = x₀)`, whose value is the size of the universe. -/
def cardSentence (τ : Vocabulary) : Formula τ := .ex 0 (.eq 0 0)

theorem cardSentence_isSentence : (cardSentence τ).IsSentence := by
  simp [cardSentence, Formula.IsSentence, Formula.freeVars]

theorem value_cardSentence (I : Interpretation S τ) :
    (cardSentence τ).value I = (Nat.card I.A : S) := by
  classical
  let := Fintype.ofFinite I.A
  simp [cardSentence, Formula.value, Formula.eval, finsum_eq_sum_of_fintype,
    Nat.card_eq_fintype_card]

/-! ### Separating with a suitable radix -/

/-- If `d ≠ 0` in a `ℚ`-algebra and `code` is injective, then `∑ᵢ b^{code i} • dᵢ = 0`
for only finitely many `b ∈ ℕ`. -/
theorem roots_finite {A ι : Type} [CommRing A] [Algebra ℚ A] [Fintype ι]
    (code : ι → ℕ) (hcode : Function.Injective code) (d : ι → A) (hd : d ≠ 0) :
    {b : ℕ | ∑ i, (b ^ code i) • d i = 0}.Finite := by
  classical
  obtain ⟨i0, hi0⟩ := Function.ne_iff.1 hd
  let B := Module.Basis.ofVectorSpace ℚ A
  have hr : B.repr (d i0) ≠ 0 := by
    intro h; exact hi0 (by simpa using h)
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hr
  let P : Polynomial ℚ := ∑ i, Polynomial.monomial (code i) (B.repr (d i) j)
  have hP : P ≠ 0 := by
    intro h0
    apply hj
    have := congrArg (fun p : Polynomial ℚ => p.coeff (code i0)) h0
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single i0 (fun i _ hi => if_neg (fun h => hi (hcode h)))
      (fun h => absurd (Finset.mem_univ _) h), if_pos rfl] at this
    simpa using this
  refine ((Polynomial.finite_setOfPred_isRoot hP).preimage
    (Nat.cast_injective.injOn (f := (Nat.cast : ℕ → ℚ)))).subset ?_
  intro b hb
  simp only [Set.mem_ofPred_eq] at hb
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Polynomial.IsRoot.def]
  have := congrArg (fun x => B.repr x j) hb
  simp only [map_sum, map_nsmul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [nsmul_eq_mul, mul_comm]
  push_cast
  rfl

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

/-- (1) ⇒ (2), main part: under the MPSP, equivalent interpretations are isomorphic. -/
theorem isomorphic_of_equivalent [Nontrivial S] (hc : Cancellative S) (ht : TorsionFree S)
    (hp : MultisetPowerSumProperty S) (I J : Interpretation S τ) (hIJ : Equivalent I J) :
    I.Isomorphic J := by
  classical
  obtain ⟨A, _, _, ι, hι⟩ :=
    (Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S).1 ⟨hc, ht⟩
  let := Fintype.ofFinite I.A
  let := Fintype.ofFinite J.A
  -- equal sizes
  set n := Nat.card I.A with hn
  have hnJ : Nat.card J.A = n := by
    have := hIJ (cardSentence τ) cardSentence_isSentence
    rw [value_cardSentence, value_cardSentence] at this
    exact (natCast_injective hc ht this).symm
  have hn0 : 0 < n := Nat.card_pos
  -- enumerations
  let eI : I.A ≃ Fin n := Finite.equivFin I.A
  let v0 : Fin n → I.A := eI.symm
  let eΛ := Fintype.equivFin (Shape τ n)
  let code : Shape τ n → ℕ := fun p => (eΛ p : ℕ)
  have hcode : Function.Injective code := fun p q h => eΛ.injective (Fin.ext h)
  let d : (Fin n → J.A) → Shape τ n → A := fun w p =>
    ι (I.π ⟨p.1, p.2.1, v0 ∘ p.2.2⟩) - ι (J.π ⟨p.1, p.2.1, w ∘ p.2.2⟩)
  -- a radix `b` that separates `v0` from every `w` with a different pattern of annotations
  let bad : Set ℕ := ⋃ w : Fin n → J.A, {b | d w ≠ 0 ∧ ∑ p, (b ^ code p) • d w p = 0}
  have hbad : bad.Finite := by
    refine Set.finite_iUnion fun w => ?_
    by_cases hw : d w = 0
    · simp [hw]
    · exact (roots_finite code hcode (d w) hw).subset fun b hb => hb.2
  obtain ⟨b, hb⟩ := hbad.infinite_compl.nonempty
  simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and]
    at hb
  let c : Shape τ n → ℕ := fun p => b ^ code p
  -- the multisets of `θ`-values agree, by the MPSP
  have hM : thetaMultiset n c I = thetaMultiset n c J := by
    by_contra hne
    obtain ⟨e, he⟩ := hp _ _ hne
    apply he
    rw [← value_psi, ← value_psi]
    exact hIJ _ (psi_isSentence τ n c hn0 e)
  have hv0 : Function.Injective v0 := eI.symm.injective
  have hmem : thetaVal n c I v0 ∈ thetaMultiset n c J := by
    rw [← hM]
    unfold thetaMultiset
    exact Multiset.mem_map_of_mem _ (by simpa using hv0)
  unfold thetaMultiset at hmem
  obtain ⟨w, hw, hwv⟩ := Multiset.mem_map.1 hmem
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  -- the annotations agree
  have hd : d w = 0 := by
    by_contra hdw
    apply hb w hdw
    have := congrArg ι hwv
    simp only [thetaVal, map_sum, map_nsmul] at this
    simp only [d, smul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    exact this.symm
  have hπ : ∀ p : Shape τ n,
      J.π ⟨p.1, p.2.1, w ∘ p.2.2⟩ = I.π ⟨p.1, p.2.1, v0 ∘ p.2.2⟩ := by
    intro p
    apply hι
    have := congrFun hd p
    simp only [d, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hwb : Function.Bijective w :=
    (Fintype.bijective_iff_injective_and_card w).2
      ⟨hw, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hnJ]⟩
  refine ⟨eI.trans (Equiv.ofBijective w hwb), fun L => ?_⟩
  have hv : v0 ∘ (eI ∘ L.args) = L.args := by funext k; simp [v0]
  have := hπ ⟨L.sign, ⟨L.rel, eI ∘ L.args⟩⟩
  dsimp only at this
  rw [hv] at this
  exact this

/-! ### (2) ⇒ (1): the two-element counterexample -/

open Classical in
/-- The interpretation on `{0, 1}` in which the diagonal atoms `R₀(i, …, i)` are annotated
`x i`, their negations `0`, and every other positive literal `0` and negative literal `1`. -/
@[reducible] noncomputable def diagInterp (R0 : τ.Sym) (x : Fin 2 → S) : Interpretation S τ where
  A := Fin 2
  π L := if L.rel = R0 ∧ ∀ j j', L.args j = L.args j' then
      (if L.sign then x (L.args ⟨0, τ.arity_pos _⟩) else 0)
    else (if L.sign then 0 else 1)

/-- The `S`-graph on `{0, 1}` with loops annotated `x 0`, `x 1` and no other edges. -/
def loopGraph (x : Fin 2 → S) : SGraph S where
  V := Fin 2
  π i j := if i = j then x i else 0
  symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

instance (x : Fin 2 → S) : Fintype (loopGraph x).V := inferInstanceAs (Fintype (Fin 2))

instance (x : Fin 2 → S) : DecidableEq (loopGraph x).V := inferInstanceAs (DecidableEq (Fin 2))

theorem loopGraph_π (x : Fin 2 → S) (i j : (loopGraph x).V) :
    (loopGraph x).π i j = if i = j then x i else 0 := rfl

/-- A map that is constant along the adjacency of a connected graph is constant. -/
theorem eq_of_reachable {V α : Type} {G : SimpleGraph V} {f : V → α}
    (h : ∀ u v, G.Adj u v → f u = f v) {u v : V} (huv : G.Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

/-- A non-constant map on a connected pattern separates the endpoints of some edge. -/
theorem exists_edge_ne {F : Pattern} (hF : F.Connected) {α : Type} (f : F.V → α)
    (hf : ¬ ∃ x, f = fun _ => x) : ∃ u v, s(u, v) ∈ F.edges ∧ f u ≠ f v := by
  by_contra hne
  push Not at hne
  apply hf
  obtain ⟨u0⟩ := (inferInstance : Nonempty F.V)
  refine ⟨f u0, funext fun v =>
    (eq_of_reachable (G := F.underlying) ?_ (hF.preconnected u0 v)).symm⟩
  intro a b hab
  simp only [Pattern.underlying, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with h | h
  · exact hne a b h
  · exact (hne b a h).symm

/-- The count of a connected pattern with `k` edges in `loopGraph x` is `x₀^k + x₁^k`. -/
theorem hom_loopGraph {F : Pattern} (hF : F.Connected) (x : Fin 2 → S) :
    hom F (loopGraph x) = ∑ i, x i ^ Multiset.card F.edges := by
  classical
  have := Fintype.ofFinite F.V
  have hconst : ∀ i : (loopGraph x).V,
      mapValue F (loopGraph x) (fun _ => i) = x i ^ Multiset.card F.edges := by
    intro i
    unfold mapValue
    have : ∀ e ∈ F.edges, (loopGraph x).weight (Sym2.map (fun _ => i) e) = x i := by
      intro e _
      induction e using Sym2.ind with
      | _ u v => simp [SGraph.weight, loopGraph_π]
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.prod_replicate]
  have hzero : ∀ f : F.V → (loopGraph x).V,
      f ∉ Finset.univ.image (fun i : (loopGraph x).V => fun _ : F.V => i) →
      mapValue F (loopGraph x) f = 0 := by
    intro f hf
    have hf' : ¬ ∃ i, f = fun _ => i := by
      rintro ⟨i, rfl⟩; exact hf (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    obtain ⟨u, v, he, hne⟩ := exists_edge_ne hF f hf'
    unfold mapValue
    apply Multiset.prod_eq_zero
    refine Multiset.mem_map.2 ⟨s(u, v), he, ?_⟩
    simp [SGraph.weight, loopGraph_π, hne]
  unfold hom
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ _)
    (fun f _ hf => hzero f hf), Finset.sum_image]
  · simp only [hconst]
    rfl
  · intro i _ j _ hij
    obtain ⟨w⟩ := (inferInstance : Nonempty F.V)
    exact congrFun hij w

/-- Equal power sums for all `k ≥ 1` make the loop graphs homomorphism indistinguishable
(by the computation in the proof of Proposition 5.1 and Lemma 2.7). -/
theorem homEquiv_loopGraph (x y : Fin 2 → S)
    (hxy : ∀ k : ℕ, 1 ≤ k → x 0 ^ k + x 1 ^ k = y 0 ^ k + y 1 ^ k) :
    HomEquiv S (loopGraph x) (loopGraph y) := by
  by_contra hne
  obtain ⟨F, hF, hFne⟩ := Lax382186.ConnectedPatterns.exists_connected _ _ hne
  apply hFne
  rw [hom_loopGraph hF, hom_loopGraph hF, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases Nat.eq_zero_or_pos (Multiset.card F.edges) with h0 | hpos
  · simp [h0]
  · exact hxy _ hpos

/-- `⋀_{j ∈ l} xᵢ = xⱼ` in `FO` (the empty conjunction is `xᵢ = xᵢ`). -/
def eqAll (i : ℕ) : List ℕ → FirstOrderLogic.Formula
  | [] => .eq i i
  | j :: l => .and (.eq i j) (eqAll i l)

/-- "Some `xⱼ` with `j ∈ l` differs from `xᵢ`", written as a disjunction over the first such `j`
(so that its value is `0` or `1`); the empty disjunction is `xᵢ ≠ xᵢ`. -/
def someNe (i : ℕ) : List ℕ → FirstOrderLogic.Formula
  | [] => .ne i i
  | j :: l => .or (.ne i j) (.and (.eq i j) (someNe i l))

open Classical in
theorem eval_eqAll (G : SGraph S) (a : ℕ → G.V) (i : ℕ) :
    ∀ l : List ℕ, (eqAll i l).eval G a = if ∀ j ∈ l, a j = a i then 1 else 0
  | [] => by simp [eqAll, FirstOrderLogic.Formula.eval]
  | j :: l => by
    simp only [eqAll, FirstOrderLogic.Formula.eval, eval_eqAll G a i l, List.mem_cons,
      forall_eq_or_imp]
    by_cases h : a i = a j
    · simp [h]
    · simp [h, Ne.symm h]

open Classical in
theorem eval_someNe (G : SGraph S) (a : ℕ → G.V) (i : ℕ) :
    ∀ l : List ℕ, (someNe i l).eval G a = if ∀ j ∈ l, a j = a i then 0 else 1
  | [] => by simp [someNe, FirstOrderLogic.Formula.eval]
  | j :: l => by
    simp only [someNe, FirstOrderLogic.Formula.eval, eval_someNe G a i l, List.mem_cons,
      forall_eq_or_imp]
    by_cases h : a i = a j
    · simp [h]
    · simp [h, Ne.symm h]

theorem freeVars_eqAll (i : ℕ) :
    ∀ l : List ℕ, ∀ v ∈ (eqAll i l).freeVars, v = i ∨ v ∈ l
  | [] => by simp [eqAll, FirstOrderLogic.Formula.freeVars]
  | j :: l => by
    intro v hv
    simp only [eqAll, FirstOrderLogic.Formula.freeVars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (h ▸ List.mem_cons_self)
    · rcases freeVars_eqAll i l v h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

theorem freeVars_someNe (i : ℕ) :
    ∀ l : List ℕ, ∀ v ∈ (someNe i l).freeVars, v = i ∨ v ∈ l
  | [] => by simp [someNe, FirstOrderLogic.Formula.freeVars]
  | j :: l => by
    intro v hv
    simp only [someNe, FirstOrderLogic.Formula.freeVars, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hv
    rcases hv with (h | h) | ((h | h) | h)
    · exact Or.inl h
    · exact Or.inr (h ▸ List.mem_cons_self)
    · exact Or.inl h
    · exact Or.inr (h ▸ List.mem_cons_self)
    · rcases freeVars_someNe i l v h with h | h
      · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)

open Classical in
/-- The translation of a literal `(¬)R xᵢ₁ … xᵢₖ`: for `R = R₀` the positive literal becomes
`E xᵢ₁ xᵢ₁ ∧ ⋀ⱼ xᵢ₁ = xᵢⱼ` and the negative one `⋁ⱼ xᵢ₁ ≠ xᵢⱼ` (as an exclusive disjunction);
for `R ≠ R₀` the positive literal becomes `xᵢ₁ ≠ xᵢ₁` and the negative one `xᵢ₁ = xᵢ₁`. -/
noncomputable def starLit (R0 : τ.Sym) (s : Bool) (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ) :
    FirstOrderLogic.Formula :=
  if R = R0 then
    (if s then .and (.rel (xs ⟨0, τ.arity_pos R⟩) (xs ⟨0, τ.arity_pos R⟩))
        (eqAll (xs ⟨0, τ.arity_pos R⟩) (List.ofFn xs))
      else someNe (xs ⟨0, τ.arity_pos R⟩) (List.ofFn xs))
  else (if s then .ne (xs ⟨0, τ.arity_pos R⟩) (xs ⟨0, τ.arity_pos R⟩)
    else .eq (xs ⟨0, τ.arity_pos R⟩) (xs ⟨0, τ.arity_pos R⟩))

/-- The translation `φ ↦ φ*` of `τ`-formulas into `FO` on graphs. -/
noncomputable def star (R0 : τ.Sym) : Formula τ → FirstOrderLogic.Formula
  | .lit s R xs => starLit R0 s R xs
  | .eq i j => .eq i j
  | .ne i j => .ne i j
  | .and φ ψ => .and (star R0 φ) (star R0 ψ)
  | .or φ ψ => .or (star R0 φ) (star R0 ψ)
  | .ex i φ => .ex i (star R0 φ)
  | .all i φ => .all i (star R0 φ)

theorem freeVars_starLit (R0 : τ.Sym) (s : Bool) (R : τ.Sym) (xs : Fin (τ.arity R) → ℕ) :
    (starLit R0 s R xs).freeVars ⊆ Finset.univ.image xs := by
  intro v hv
  have key : v = xs ⟨0, τ.arity_pos R⟩ ∨ v ∈ List.ofFn xs := by
    unfold starLit at hv
    split_ifs at hv
    · simp only [FirstOrderLogic.Formula.freeVars, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton, or_self] at hv
      rcases hv with h | h
      · exact Or.inl h
      · exact freeVars_eqAll _ _ v h
    · exact freeVars_someNe _ _ v hv
    · simp [FirstOrderLogic.Formula.freeVars] at hv; exact Or.inl hv
    · simp [FirstOrderLogic.Formula.freeVars] at hv; exact Or.inl hv
  rcases key with rfl | h
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · obtain ⟨m, rfl⟩ := List.mem_ofFn.1 h
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem freeVars_star (R0 : τ.Sym) : ∀ φ : Formula τ, (star R0 φ).freeVars ⊆ φ.freeVars
  | .lit s R xs => freeVars_starLit R0 s R xs
  | .eq _ _ => subset_rfl
  | .ne _ _ => subset_rfl
  | .and φ ψ => Finset.union_subset_union (freeVars_star R0 φ) (freeVars_star R0 ψ)
  | .or φ ψ => Finset.union_subset_union (freeVars_star R0 φ) (freeVars_star R0 ψ)
  | .ex _ φ => Finset.erase_subset_erase _ (freeVars_star R0 φ)
  | .all _ φ => Finset.erase_subset_erase _ (freeVars_star R0 φ)

theorem diag_iff {k : ℕ} {V : Type} (f : Fin k → V) (i0 : Fin k) (a : ℕ → V)
    (xs : Fin k → ℕ) (hf : f = a ∘ xs) :
    (∀ j j', f j = f j') ↔ ∀ v ∈ List.ofFn xs, a v = a (xs i0) := by
  subst hf
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Function.comp_apply]
  exact ⟨fun h j => h j i0, fun h j j' => (h j).trans (h j').symm⟩

theorem eval_star (R0 : τ.Sym) (x : Fin 2 → S) :
    ∀ (φ : Formula τ) (a : ℕ → (loopGraph x).V),
      φ.eval (diagInterp R0 x) a = (star R0 φ).eval (loopGraph x) a
  | .lit s R xs, a => by
    have hd := diag_iff (a ∘ xs) ⟨0, τ.arity_pos R⟩ a xs rfl
    show (diagInterp R0 x).π ⟨s, R, a ∘ xs⟩ = (starLit R0 s R xs).eval (loopGraph x) a
    unfold starLit
    by_cases hR : R = R0
    · subst hR
      cases s
      · rw [if_pos rfl, if_neg Bool.false_ne_true]
        refine Eq.trans ?_ (eval_someNe (loopGraph x) a _ _).symm
        simp only [diagInterp, true_and, Bool.false_eq_true, if_false]
        split_ifs with h1 h2 h2
        · rfl
        · exact absurd (hd.1 h1) h2
        · exact absurd (hd.2 h2) h1
        · rfl
      · rw [if_pos rfl, if_pos rfl]
        simp only [FirstOrderLogic.Formula.eval]
        refine Eq.trans ?_ (congrArg _ (eval_eqAll (loopGraph x) a _ _)).symm
        rw [loopGraph_π, if_pos rfl]
        simp only [true_and, if_true]
        split_ifs with h1 h2 h2
        · exact (mul_one _).symm
        · exact absurd (hd.1 h1) h2
        · exact absurd (hd.2 h2) h1
        · exact (mul_zero _).symm
    · rw [if_neg hR]
      cases s <;> simp [diagInterp, hR, FirstOrderLogic.Formula.eval]
  | .eq _ _, a => rfl
  | .ne _ _, a => rfl
  | .and φ ψ, a => by
    simp only [Formula.eval, star, FirstOrderLogic.Formula.eval]
    rw [eval_star R0 x φ a, eval_star R0 x ψ a]
  | .or φ ψ, a => by
    simp only [Formula.eval, star, FirstOrderLogic.Formula.eval]
    rw [eval_star R0 x φ a, eval_star R0 x ψ a]
  | .ex i φ, a => by
    simp only [Formula.eval, star, FirstOrderLogic.Formula.eval]
    exact finsum_congr fun v => eval_star R0 x φ _
  | .all i φ, a => by
    simp only [Formula.eval, star, FirstOrderLogic.Formula.eval]
    exact finprod_congr fun v => eval_star R0 x φ _

/-- Homomorphism indistinguishable loop graphs give equivalent interpretations, by
Theorem 4.1(4) applied to `φ*`. -/
theorem equivalent_diagInterp (hc : Cancellative S) (ht : TorsionFree S) (R0 : τ.Sym)
    (x y : Fin 2 → S) (hxy : HomEquiv S (loopGraph x) (loopGraph y)) :
    Equivalent (diagInterp R0 x) (diagInterp R0 y) := by
  obtain ⟨A, _, _, ι, hι⟩ :=
    (Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S).1 ⟨hc, ht⟩
  intro φ hφ
  have hs : (star R0 φ).IsSentence := by
    unfold FirstOrderLogic.Formula.IsSentence
    exact Finset.subset_empty.1 (hφ ▸ freeVars_star R0 φ)
  obtain ⟨m, F, α, -, hF⟩ := Lax382186.LogicHomCountTranslation.full hc ht ι hι
    (star R0 φ).vars.card (star R0 φ).qr (star R0 φ) hs (Nat.le_succ _) le_rfl 2
  have h1 : φ.value (diagInterp R0 x) = (star R0 φ).value (loopGraph x) := eval_star R0 x φ _
  have h2 : φ.value (diagInterp R0 y) = (star R0 φ).value (loopGraph y) := eval_star R0 y φ _
  have hcard : ∀ z : Fin 2 → S, Nat.card (loopGraph z).V = 2 := fun z => Nat.card_fin 2
  apply hι
  rw [h1, h2, ← hF _ (hcard x), ← hF _ (hcard y)]
  exact Finset.sum_congr rfl fun i _ => by rw [hxy (F i) trivial]

theorem modelDefining_diagInterp [Nontrivial S] (R0 : τ.Sym) (x : Fin 2 → S)
    (hx : ∀ i, x i ≠ 0) : (diagInterp R0 x).ModelDefining := by
  have hx' : ∀ i : (diagInterp R0 x).A, x i ≠ 0 := hx
  rintro ⟨s, R, args⟩
  cases s <;> by_cases h : R = R0 ∧ ∀ j j', args j = args j' <;>
    simp [diagInterp, Literal.complement, h, hx']

omit [CommSemiring S] in
theorem univ_map_two (f : Fin 2 → S) :
    (Finset.univ : Finset (Fin 2)).val.map f = {f 0, f 1} := by
  rw [Fin.univ_val_map]
  simp [List.ofFn_succ]
  rfl

theorem not_isomorphic_diagInterp (R0 : τ.Sym) (x y : Fin 2 → S)
    (h : ({x 0, x 1} : Multiset S) ≠ {y 0, y 1}) :
    ¬ (diagInterp R0 x).Isomorphic (diagInterp R0 y) := by
  rintro ⟨g, hg⟩
  let g' : Fin 2 ≃ Fin 2 := g
  have hd : ∀ i : Fin 2, y (g' i) = x i := by
    intro i
    have := hg ⟨true, R0, fun _ => i⟩
    simpa [diagInterp, g'] using this
  apply h
  calc ({x 0, x 1} : Multiset S) = (Finset.univ : Finset (Fin 2)).val.map x :=
        (univ_map_two x).symm
    _ = ((Finset.univ : Finset (Fin 2)).val.map g').map y := by
        rw [Multiset.map_map]; exact Multiset.map_congr rfl fun i _ => (hd i).symm
    _ = (Finset.univ : Finset (Fin 2)).val.map y := by rw [Multiset.map_univ_val_equiv]
    _ = {y 0, y 1} := univ_map_two y

/--
---
conclusion: Lax382186.InterpretationsIsomorphism.powerSumProperty_iff
---
(1) ⇒ (2): isomorphic interpretations are equivalent; conversely the sentences `ψ_{e,b}`
(over all literal shapes) force, via the MPSP and a `ℚ`-algebra embedding (Prop 3.7), equal
multisets of radix-`b` encodings of enumerations, and a radix avoiding finitely many polynomial
roots yields an isomorphism. (2) ⇒ (1): a two-element witness (Lemma D.2) gives two-element
interpretations annotating the diagonal atoms `R₀(a, …, a)` of a fixed symbol `R₀` that are not
isomorphic but equivalent, since `φ ↦ φ*` reduces to `FO` on loop graphs, which have equal
homomorphism counts (Lemma 2.7), hence equal values (Theorem 4.1(4)).
-/
theorem powerSumProperty_iff {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) (τ : Vocabulary) (hτ : Nonempty τ.Sym) :
    MultisetPowerSumProperty S ↔
      ∀ (I J : Interpretation S τ), I.ModelDefining → J.ModelDefining →
        (Equivalent I J ↔ I.Isomorphic J) := by
  constructor
  · intro hp I J _ _
    exact ⟨isomorphic_of_equivalent hc ht hp I J, equivalent_of_isomorphic⟩
  · intro h
    by_contra hp
    obtain ⟨R0⟩ := hτ
    obtain ⟨x₁, x₂, y₁, y₂, hx₁, hx₂, hy₁, hy₂, hne, hpow⟩ :=
      Lax382186.TwoElementWitness.exists_witness hc ht hp
    let x : Fin 2 → S := ![x₁, x₂]
    let y : Fin 2 → S := ![y₁, y₂]
    have hx : ∀ i, x i ≠ 0 := fun i => by fin_cases i <;> simpa [x]
    have hy : ∀ i, y i ≠ 0 := fun i => by fin_cases i <;> simpa [y]
    apply not_isomorphic_diagInterp R0 x y (by simpa [x, y] using hne)
    exact (h (diagInterp R0 x) (diagInterp R0 y) (modelDefining_diagInterp R0 x hx)
      (modelDefining_diagInterp R0 y hy)).1
      (equivalent_diagInterp hc ht R0 x y (homEquiv_loopGraph x y fun k hk => by
        simpa [x, y] using hpow k hk))

end Lax382186Proofs.InterpretationsIsomorphism
