import Lax382186.LovaszTheorem
import Lax382186.ConnectedPatterns
import Lax382186.FullLogicToHomCounts
import Lax382186.EmbeddingCharacterisations
import Lax382186.PowerSumImpliesCancellative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Set.Finite.Basic

/-! Proofs of Proposition 5.1 and Theorem 5.2 (Lovász' theorem over semirings). -/

namespace Lax382186Proofs.LovaszTheorem

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.SemiringProperties Lax382186.FirstOrderLogic

variable {S : Type} [CommSemiring S]

/-! ### Proposition 5.1: graphs with loops only -/

/-- The `S`-graph whose vertices are the entries of the non-empty list `l`, the `i`-th vertex
carrying a loop annotated `l[i]`, and no other edges. -/
def loopGraph (l : List S) (hl : l ≠ []) : SGraph S where
  V := Fin l.length
  nonempty := ⟨⟨0, List.length_pos_of_ne_nil hl⟩⟩
  π i j := if i = j then l.get i else 0
  symm i j := by
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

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
  refine ⟨f u0, funext fun v => (eq_of_reachable (G := F.underlying) ?_ (hF.preconnected u0 v)).symm⟩
  intro a b hab
  simp only [Pattern.underlying, SimpleGraph.fromRel_adj] at hab
  rcases hab.2 with h | h
  · exact hne a b h
  · exact (hne b a h).symm

instance (l : List S) (hl : l ≠ []) : Fintype (loopGraph l hl).V :=
  inferInstanceAs (Fintype (Fin l.length))

instance (l : List S) (hl : l ≠ []) : DecidableEq (loopGraph l hl).V :=
  inferInstanceAs (DecidableEq (Fin l.length))

theorem loopGraph_π (l : List S) (hl : l ≠ []) (i j : (loopGraph l hl).V) :
    (loopGraph l hl).π i j = if i = j then l.get (i : Fin l.length) else 0 := rfl

/-- The count of a connected pattern with `k` edges in a loop graph is the `k`-th power sum. -/
theorem hom_loopGraph {F : Pattern} (hF : F.Connected) (l : List S) (hl : l ≠ []) :
    hom F (loopGraph l hl) = ((l : Multiset S).map (· ^ Multiset.card F.edges)).sum := by
  classical
  have := Fintype.ofFinite F.V
  have hconst : ∀ x : (loopGraph l hl).V,
      mapValue F (loopGraph l hl) (fun _ => x) = l.get x ^ Multiset.card F.edges := by
    intro x
    unfold mapValue
    have : ∀ e ∈ F.edges, (loopGraph l hl).weight (Sym2.map (fun _ => x) e) = l.get x := by
      intro e _
      induction e using Sym2.ind with
      | _ u v => simp [SGraph.weight, loopGraph_π]
    rw [Multiset.map_congr rfl this, Multiset.map_const', Multiset.prod_replicate]
  have hzero : ∀ f : F.V → (loopGraph l hl).V,
      f ∉ Finset.univ.image (fun x : (loopGraph l hl).V => fun _ : F.V => x) →
      mapValue F (loopGraph l hl) f = 0 := by
    intro f hf
    have hf' : ¬ ∃ x, f = fun _ => x := by
      rintro ⟨x, rfl⟩; exact hf (Finset.mem_image.2 ⟨x, Finset.mem_univ _, rfl⟩)
    obtain ⟨u, v, he, hne⟩ := exists_edge_ne hF f hf'
    unfold mapValue
    apply Multiset.prod_eq_zero
    refine Multiset.mem_map.2 ⟨s(u, v), he, ?_⟩
    simp [SGraph.weight, loopGraph_π, hne]
  unfold hom
  rw [finsum_eq_sum_of_fintype, ← Finset.sum_subset (Finset.subset_univ _)
    (fun f _ hf => hzero f hf), Finset.sum_image]
  · simp only [hconst]
    rw [show (l : Multiset S) = (Finset.univ : Finset (Fin l.length)).val.map l.get by
      rw [Fin.univ_val_map, List.ofFn_get]]
    rw [Multiset.map_map]
    rfl
  · intro x _ y _ hxy
    obtain ⟨w⟩ := (inferInstance : Nonempty F.V)
    exact congrFun hxy w

/-- The multiset of loop annotations of a loop graph is its list. -/
theorem diag_loopGraph (l : List S) (hl : l ≠ []) :
    Finset.univ.val.map (fun x => (loopGraph l hl).π x x) = (l : Multiset S) := by
  simp only [loopGraph_π, if_true]
  exact (Fin.univ_val_map _).trans (congrArg _ (List.ofFn_get l))

/--
---
conclusion: Lax382186.LovaszTheorem.powerSumProperty_of_homEquiv_iff_isomorphic
---
If the MPSP fails for `A ≠ B` (padded with a `0`), the graphs with loops annotated by `A` and
`B` have equal counts from every connected pattern (the power sums), hence are equivalent by
Lemma 2.7, but are not isomorphic since their multisets of loop annotations differ.
-/
theorem powerSumProperty_of_homEquiv_iff_isomorphic {S : Type} [CommSemiring S]
    (h : ∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) :
    MultisetPowerSumProperty S := by
  intro A B hAB
  by_contra hall
  push Not at hall
  set lA := (0 ::ₘ A).toList with hlA
  set lB := (0 ::ₘ B).toList with hlB
  have cA : (lA : Multiset S) = 0 ::ₘ A := Multiset.coe_toList _
  have cB : (lB : Multiset S) = 0 ::ₘ B := Multiset.coe_toList _
  have nA : lA ≠ [] := fun h0 => Multiset.cons_ne_zero (by rw [← cA, h0]; rfl)
  have nB : lB ≠ [] := fun h0 => Multiset.cons_ne_zero (by rw [← cB, h0]; rfl)
  have hequiv : HomEquiv S (loopGraph lA nA) (loopGraph lB nB) := by
    by_contra hne
    obtain ⟨F, hF, hFne⟩ := Lax382186.ConnectedPatterns.exists_connected _ _ hne
    apply hFne
    rw [hom_loopGraph hF, hom_loopGraph hF, cA, cB, Multiset.map_cons, Multiset.map_cons,
      Multiset.sum_cons, Multiset.sum_cons, hall]
  obtain ⟨g, hg⟩ := (h _ _).1 hequiv
  apply hAB
  rw [← Multiset.cons_inj_right (0 : S), ← cA, ← cB, ← diag_loopGraph lA nA,
    ← diag_loopGraph lB nB]
  rw [← Multiset.map_univ_val_equiv g, Multiset.map_map]
  exact Multiset.map_congr rfl fun x _ => (hg x x).symm

/-! ### Theorem 5.2: formulas -/

namespace F

/-- Disjunction of a list of formulas (the empty disjunction is the false atom `x₀ ≠ x₀`). -/
def disjL : List Formula → Formula
  | [] => .ne 0 0
  | φ :: l => .or φ (disjL l)

/-- Conjunction of a list of formulas (the empty conjunction is the true atom `x₀ = x₀`). -/
def conjL : List Formula → Formula
  | [] => .eq 0 0
  | φ :: l => .and φ (conjL l)

/-- `∃ x₀ … ∃ x_{m-1} φ`. -/
def exs : ℕ → Formula → Formula
  | 0, φ => φ
  | m + 1, φ => exs m (.ex m φ)

theorem eval_disjL (G : SGraph S) (a : ℕ → G.V) :
    ∀ l : List Formula, (disjL l).eval G a = (l.map fun φ => φ.eval G a).sum
  | [] => by simp [disjL, Formula.eval]
  | φ :: l => by simp [disjL, Formula.eval, eval_disjL G a l]

theorem eval_conjL (G : SGraph S) (a : ℕ → G.V) :
    ∀ l : List Formula, (conjL l).eval G a = (l.map fun φ => φ.eval G a).prod
  | [] => by simp [conjL, Formula.eval]
  | φ :: l => by simp [conjL, Formula.eval, eval_conjL G a l]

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

theorem eval_exs (G : SGraph S) [Fintype G.V] :
    ∀ (m : ℕ) (φ : Formula) (a : ℕ → G.V),
      (exs m φ).eval G a = ∑ v : Fin m → G.V, φ.eval G (ext v a)
  | 0, φ, a => by
    simp only [exs, Fintype.sum_unique]
    congr 1
  | m + 1, φ, a => by
    rw [exs, eval_exs G m]
    simp only [Formula.eval, finsum_eq_sum_of_fintype, update_ext]
    rw [← (Fin.snocEquiv fun _ => G.V).sum_comp, Fintype.sum_prod_type_right]
    rfl

theorem mem_freeVars_exs : ∀ (m : ℕ) (φ : Formula) (x : ℕ),
    x ∈ (exs m φ).freeVars → x ∈ φ.freeVars ∧ m ≤ x
  | 0, φ, x, h => ⟨h, Nat.zero_le _⟩
  | m + 1, φ, x, h => by
    obtain ⟨h1, h2⟩ := mem_freeVars_exs m _ x h
    simp only [Formula.freeVars, Finset.mem_erase] at h1
    exact ⟨h1.2, by omega⟩

/-- All free variables are below `n`. -/
def Bounded (n : ℕ) (φ : Formula) : Prop := ∀ x ∈ φ.freeVars, x < n

theorem bounded_disjL {n : ℕ} (hn : 0 < n) :
    ∀ l : List Formula, (∀ φ ∈ l, Bounded n φ) → Bounded n (disjL l)
  | [], _ => by intro x hx; simp [disjL, Formula.freeVars] at hx; omega
  | φ :: l, h => by
    intro x hx
    simp only [disjL, Formula.freeVars, Finset.mem_union] at hx
    rcases hx with hx | hx
    · exact h φ (List.mem_cons_self) x hx
    · exact bounded_disjL hn l (fun ψ hψ => h ψ (List.mem_cons_of_mem _ hψ)) x hx

theorem bounded_conjL {n : ℕ} (hn : 0 < n) :
    ∀ l : List Formula, (∀ φ ∈ l, Bounded n φ) → Bounded n (conjL l)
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

variable (n : ℕ) (c : Fin n × Fin n → ℕ)

/-- `θ(x̄) = ⋁_{i,j} ⋁_{c(i,j) copies} E xᵢ xⱼ`, whose value is `∑ c(i,j) • π(xᵢ, xⱼ)`. -/
noncomputable def theta : Formula :=
  disjL ((Finset.univ : Finset (Fin n × Fin n)).toList.map fun p =>
    disjL (List.replicate (c p) (.rel p.1 p.2)))

/-- `⋀_{i ≠ j} xᵢ ≠ xⱼ`. -/
noncomputable def distinct : Formula :=
  conjL ((Finset.univ : Finset (Fin n × Fin n)).toList.map fun p =>
    if p.1 = p.2 then .eq 0 0 else .ne p.1 p.2)

/-- `ψ_e = ∃ x₀ … x_{n-1} (⋀_{i ≠ j} xᵢ ≠ xⱼ ∧ θ^e)`. -/
noncomputable def psi (e : ℕ) : Formula :=
  exs n (.and (distinct n) (conjL (List.replicate e (theta n c))))

theorem psi_isSentence (hn : 0 < n) (e : ℕ) : (psi n c e).IsSentence := by
  have hb : Bounded n (.and (distinct n) (conjL (List.replicate e (theta n c)))) := by
    have ht : Bounded n (theta n c) := by
      refine bounded_disjL hn _ fun φ hφ => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hφ
      refine bounded_disjL hn _ fun ψ hψ => ?_
      rw [(List.mem_replicate.1 hψ).2]
      intro x hx
      simp only [Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Fin.is_lt _
    have hd : Bounded n (distinct n) := by
      refine bounded_conjL hn _ fun φ hφ => ?_
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hφ
      intro x hx
      split_ifs at hx
      · simp [Formula.freeVars] at hx; omega
      · simp only [Formula.freeVars, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> exact Fin.is_lt _
    have hc : Bounded n (conjL (List.replicate e (theta n c))) :=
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

/-- The value of `θ` under `v`. -/
noncomputable def thetaVal (G : SGraph S) (v : Fin n → G.V) : S :=
  ∑ p : Fin n × Fin n, c p • G.π (v p.1) (v p.2)

theorem eval_theta (G : SGraph S) (v : Fin n → G.V) (a : ℕ → G.V) :
    (theta n c).eval G (ext v a) = thetaVal n c G v := by
  rw [theta, eval_disjL, List.map_map, Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, eval_disjL, List.map_replicate, List.sum_replicate]
  simp [Formula.eval, ext]

open Classical in
theorem eval_distinct (G : SGraph S) (v : Fin n → G.V) (a : ℕ → G.V) :
    (distinct n).eval G (ext v a) = if Function.Injective v then 1 else 0 := by
  classical
  rw [distinct, eval_conjL, List.map_map, Finset.prod_map_toList]
  have hp : ∀ p : Fin n × Fin n, ((fun φ => φ.eval G (ext v a)) ∘
      fun p : Fin n × Fin n => if p.1 = p.2 then Formula.eq 0 0 else Formula.ne p.1 p.2) p =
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

/-- The multiset of values of `θ` over all enumerations of the vertices. -/
noncomputable def thetaMultiset (G : SGraph S) : Multiset S :=
  letI := Fintype.ofFinite G.V
  letI := Classical.decPred (fun v : Fin n → G.V => Function.Injective v)
  ((Finset.univ.filter fun v : Fin n → G.V => Function.Injective v).val.map
    (thetaVal n c G))

theorem value_psi (G : SGraph S) (e : ℕ) :
    (psi n c e).value G = ((thetaMultiset n c G).map (· ^ e)).sum := by
  classical
  let := Fintype.ofFinite G.V
  unfold Formula.value psi thetaMultiset
  rw [eval_exs]
  simp only [Formula.eval, eval_distinct, eval_conjL, List.map_replicate, List.prod_replicate,
    eval_theta, Multiset.map_map, Function.comp_def]
  rw [← Finset.sum_eq_multiset_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : Function.Injective v <;> simp [h]

end Formulas

/-! ### Theorem 5.2: separating with infinitely many radices -/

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

/-- The edgeless one-vertex pattern. -/
def point : Pattern where
  V := Unit
  edges := 0

instance : Fintype point.V := inferInstanceAs (Fintype Unit)

instance : DecidableEq point.V := inferInstanceAs (DecidableEq Unit)

theorem hom_point (G : SGraph S) : hom point G = (Nat.card G.V : S) := by
  classical
  let := Fintype.ofFinite G.V
  have h1 : ∀ f : point.V → G.V, mapValue point G f = 1 := fun f => by
    rw [mapValue, show point.edges = 0 from rfl, Multiset.map_zero, Multiset.prod_zero]
  unfold hom
  rw [finsum_congr h1, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, show Fintype.card point.V = 1 from rfl, pow_one, nsmul_one,
    Nat.card_eq_fintype_card]

theorem weight_map_equiv {G H : SGraph S} (g : G.V ≃ H.V)
    (hg : ∀ u v, H.π (g u) (g v) = G.π u v) (e : Sym2 G.V) :
    H.weight (Sym2.map g e) = G.weight e := by
  induction e using Sym2.ind with
  | _ u v => exact hg u v

/-- Homomorphism counts are isomorphism invariant. -/
theorem hom_eq_of_isomorphic {G H : SGraph S} (h : G.Isomorphic H) (F : Pattern) :
    hom F G = hom F H := by
  obtain ⟨g, hg⟩ := h
  unfold hom
  rw [← finsum_comp_equiv (Equiv.arrowCongr (Equiv.refl F.V) g)]
  refine finsum_congr fun f => ?_
  unfold mapValue
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  simp only [Equiv.arrowCongr_apply]
  rw [← Sym2.map_map]
  exact (weight_map_equiv g hg _).symm

/-- The main direction of Theorem 5.2. -/
theorem isomorphic_of_homEquiv [Nontrivial S] (hp : MultisetPowerSumProperty S)
    (G H : SGraph S) (hGH : HomEquiv S G H) : G.Isomorphic H := by
  classical
  obtain ⟨hc, ht⟩ := Lax382186.PowerSumImpliesCancellative.cancellative_and_torsionFree hp
  obtain ⟨A, _, _, ι, hι⟩ :=
    (Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S).1 ⟨hc, ht⟩
  let := Fintype.ofFinite G.V
  let := Fintype.ofFinite H.V
  -- equal orders
  set n := Nat.card G.V with hn
  have hnH : Nat.card H.V = n := by
    have := hGH point trivial
    rw [hom_point, hom_point] at this
    exact (natCast_injective hc ht this).symm
  have hn0 : 0 < n := Nat.card_pos
  -- sentences have equal values (Lemma 4.7)
  have hval : ∀ φ : Formula, φ.IsSentence → φ.value G = φ.value H := by
    intro φ hs
    obtain ⟨m, F, α, -, hF⟩ := Lax382186.FullLogicToHomCounts.exists_linear_combination hc ht
      ι hι φ.vars.card φ.qr n φ hs le_rfl le_rfl
    apply hι
    rw [← hF G rfl, ← hF H hnH]
    exact Finset.sum_congr rfl fun i _ => by rw [hGH (F i) trivial]
  -- enumerations
  let eG : G.V ≃ Fin n := Finite.equivFin G.V
  let v0 : Fin n → G.V := eG.symm
  let code : Fin n × Fin n → ℕ := fun p => (finProdFinEquiv p : ℕ)
  have hcode : Function.Injective code := fun p q h =>
    finProdFinEquiv.injective (Fin.ext h)
  let d : (Fin n → H.V) → Fin n × Fin n → A := fun w p =>
    ι (G.π (v0 p.1) (v0 p.2)) - ι (H.π (w p.1) (w p.2))
  -- a radix `b` that separates `v0` from every `w` with a different pattern of annotations
  let bad : Set ℕ := ⋃ w : Fin n → H.V, {b | d w ≠ 0 ∧ ∑ p, (b ^ code p) • d w p = 0}
  have hbad : bad.Finite := by
    refine Set.finite_iUnion fun w => ?_
    by_cases hw : d w = 0
    · simp [hw]
    · exact (roots_finite code hcode (d w) hw).subset fun b hb => hb.2
  obtain ⟨b, hb⟩ := hbad.infinite_compl.nonempty
  simp only [bad, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_and]
    at hb
  let c : Fin n × Fin n → ℕ := fun p => b ^ code p
  -- the multisets of `θ`-values agree, by the MPSP
  have hM : thetaMultiset n c G = thetaMultiset n c H := by
    by_contra hne
    obtain ⟨e, he⟩ := hp _ _ hne
    apply he
    rw [← value_psi, ← value_psi]
    exact hval _ (psi_isSentence n c hn0 e)
  have hv0 : Function.Injective v0 := eG.symm.injective
  have hmem : thetaVal n c G v0 ∈ thetaMultiset n c H := by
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
  have hπ : ∀ i j : Fin n, H.π (w i) (w j) = G.π (v0 i) (v0 j) := by
    intro i j
    apply hι
    have := congrFun hd (i, j)
    simp only [d, Pi.zero_apply, sub_eq_zero] at this
    exact this.symm
  have hwb : Function.Bijective w :=
    (Fintype.bijective_iff_injective_and_card w).2
      ⟨hw, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hnH]⟩
  refine ⟨eG.trans (Equiv.ofBijective w hwb), fun u u' => ?_⟩
  simp only [Equiv.trans_apply, Equiv.ofBijective_apply]
  rw [hπ]
  simp [v0]

/--
---
conclusion: Lax382186.LovaszTheorem.homEquiv_iff_isomorphic_iff
---
Necessity is Proposition 5.1. Conversely, under the MPSP (so `S` is cancellative and
torsion-free, Prop 3.5, and embeds into a `ℚ`-algebra, Prop 3.7), equivalent graphs satisfy the
same sentences (Lemma 4.7); the sentences `ψ_{e,b}` force equal multisets of radix-`b` encodings
of all vertex enumerations, and for `b` avoiding the finitely many roots of the resulting
polynomials one enumeration pair yields an isomorphism.
-/
theorem homEquiv_iff_isomorphic_iff {S : Type} [CommSemiring S] :
    (∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) ↔ MultisetPowerSumProperty S := by
  constructor
  · exact Lax382186.LovaszTheorem.powerSumProperty_of_homEquiv_iff_isomorphic
  · intro hp
    rcases subsingleton_or_nontrivial S with hS | hS
    · exfalso
      obtain ⟨k, hk⟩ := hp 0 {0} (Multiset.singleton_ne_zero 0).symm
      exact hk (Subsingleton.elim _ _)
    · intro G H
      exact ⟨isomorphic_of_homEquiv hp G H, fun h F _ => hom_eq_of_isomorphic h F⟩

end Lax382186Proofs.LovaszTheorem
