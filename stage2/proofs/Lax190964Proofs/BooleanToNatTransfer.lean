import Lax190964.BooleanToNatTransfer
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
Proof of Lemma 6.8, following the paper's proof, which follows the proof of
[Cat+24, Theorem 5.2] (ten Cate, Dalmau, Kolaitis and Wu, *When Do Homomorphism Counts Help in
Query Algorithms?*, ICDT 2024; numbering as in arXiv 2304.06294).

Write `G₀, H₀` for the `{0,1}`-valued `ℕ`-graphs of `G, H`. If all counts `hom(F_i, G)` vanish,
take `G' = G₀`, `H' = H₀`. Otherwise let `𝓕′ = (F_i)_{i ∈ I}` be the patterns that map into `G`
(equivalently into `H`). As in [Cat+24, proof of Thm 5.2], the tuple `𝓗 ⊇ 𝓕′` consists of
(i) the `F_i`, `i ∈ I`, and (ii) for each pair `i, i' ∈ I` with no surjective homomorphism
`F_i → F_i'`, an induced subgraph of `F_i'` given by [Cat+24, Lemma 5.4]; every member of `𝓗`
maps into `G` and `H`. [Cat+24, Lemma 5.3] gives an integer polynomial `p` with constant term `0`
and `c ≥ 1` such that `p(hom(F_i, 𝓗)) = c · (hom(F_i, H₀) - hom(F_i, G₀))` for all `i` (`(⋆)`).
Splitting `p = p_A - p_B` and reading `p_A, p_B` as graphs `A, B` (sum = disjoint union,
product = categorical product, `x_j ↦` the `j`-th member of `𝓗`), set `G' = A ⊔ c·G₀` and
`H' = B ⊔ c·H₀`. By [Cat+24, Lemma 5.5] and [Cat+24, Prop 2.1] the `ℕ`-counts agree, and
`G' ≡^𝔹 G`, `H' ≡^𝔹 H` since `G₀ ⊆ G'` and `A` maps into `G₀` (likewise for `H`).

The cited results of [Cat+24] (Prop 2.1, Lemmas 5.3, 5.4, 5.5 and the construction of `𝓗`) are
proved below, in the instances needed here.
-/

namespace Lax190964Proofs.BooleanToNatTransfer

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings

/-! ## The Boolean semiring -/

theorem bool_cases (x : Boolean) : x = 0 ∨ x = 1 := by
  cases x with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

theorem bool_one_add (x : Boolean) : 1 + x = 1 := by
  rcases bool_cases x with rfl | rfl <;> rfl

theorem bool_natCast (n : ℕ) : (n : Boolean) = 0 ↔ n = 0 := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.cast_succ, add_comm, bool_one_add]
    simp

/-- Two natural numbers have the same Boolean image iff both or neither vanish. -/
theorem cast_eq_of_iff {a b : ℕ} (h : a = 0 ↔ b = 0) : (a : Boolean) = (b : Boolean) := by
  by_cases ha : a = 0
  · rw [ha, h.1 ha]
  · have hb : b ≠ 0 := mt h.2 ha
    rcases bool_cases (a : Boolean) with h1 | h1
    · exact absurd ((bool_natCast a).1 h1) ha
    rcases bool_cases (b : Boolean) with h2 | h2
    · exact absurd ((bool_natCast b).1 h2) hb
    rw [h1, h2]

/-! ## Counts -/

theorem hom_eq_sum {S : Type} [CommSemiring S] (F : Pattern) (X : SGraph S) [Fintype F.V]
    [DecidableEq F.V] [Fintype X.V] : hom F X = ∑ f : F.V → X.V, mapValue F X f :=
  finsum_eq_sum_of_fintype _

theorem hom_map_cast (F : Pattern) (X : SGraph ℕ) :
    hom F (X.map (Nat.castRingHom Boolean)) = Nat.castRingHom Boolean (hom F X) := by
  unfold hom
  rw [map_finsum _ (Set.toFinite _)]
  refine finsum_congr fun f => ?_
  unfold mapValue
  rw [map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ u v => rfl

/-- A count is nonzero iff some map sends every edge to an edge of nonzero weight. -/
theorem hom_ne_zero_iff (F : Pattern) (X : SGraph ℕ) :
    hom F X ≠ 0 ↔ ∃ f : F.V → X.V, ∀ e ∈ F.edges, X.weight (Sym2.map f e) ≠ 0 := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite X.V
  rw [hom_eq_sum, Ne, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_implies, not_forall, mapValue, Multiset.prod_eq_zero_iff,
    Multiset.mem_map, not_exists, not_and]

/-! ## Graph constructions over `ℕ` -/

/-- An `ℕ`-graph with all annotations in `{0, 1}`. -/
def ZO (X : SGraph ℕ) : Prop := ∀ u v, X.π u v ≤ 1

/-- Decidable equality on `𝔹`, used locally for `toNat`. -/
@[instance_reducible] def boolDecEq : DecidableEq Boolean := inferInstanceAs (DecidableEq Bool)

attribute [local instance] boolDecEq

/-- The `{0,1}`-valued `ℕ`-graph of a Boolean graph. -/
def toNat (X : SGraph Boolean) : SGraph ℕ where
  V := X.V
  π u v := if X.π u v = 1 then 1 else 0
  symm u v := by rw [X.symm]

theorem toNat_map (X : SGraph Boolean) : (toNat X).map (Nat.castRingHom Boolean) = X := by
  obtain ⟨V, π, symm⟩ := X
  simp only [SGraph.map, toNat]
  congr
  funext u v
  rcases bool_cases (π u v) with h | h <;> simp [h]

theorem hom_toNat (F : Pattern) (X : SGraph Boolean) :
    hom F X = Nat.castRingHom Boolean (hom F (toNat X)) := by
  rw [← hom_map_cast, toNat_map]

/-- Disjoint union. -/
def dunion (X Y : SGraph ℕ) : SGraph ℕ where
  V := X.V ⊕ Y.V
  π
    | .inl a, .inl b => X.π a b
    | .inr a, .inr b => Y.π a b
    | _, _ => 0
  symm u v := by
    rcases u with a | a <;> rcases v with b | b
    · exact X.symm a b
    · rfl
    · rfl
    · exact Y.symm a b

/-- Categorical product. -/
def dprod {S : Type} [CommSemiring S] (X Y : SGraph S) : SGraph S where
  V := X.V × Y.V
  π u v := X.π u.1 v.1 * Y.π u.2 v.2
  symm u v := by rw [X.symm, Y.symm]

/-- A single looped vertex (the unit of the categorical product). -/
def loopPt : SGraph ℕ where
  V := Unit
  π _ _ := 1
  symm _ _ := rfl

open Classical in
/-- The subgraph of a pattern graph induced by a non-empty vertex set `S`, as a `{0,1}`-graph
(a pair of vertices of `S` is an edge iff it is an edge of `F`). -/
noncomputable def indSub (F : Pattern) (S : Set F.V) (hS : S.Nonempty) : SGraph ℕ where
  V := S
  nonempty := hS.to_subtype
  π u v := if s(u.1, v.1) ∈ F.edges then 1 else 0
  symm u v := by rw [Sym2.eq_swap]

/-- `X^n` for the categorical product; `X^0` is the looped vertex. -/
def powG (X : SGraph ℕ) : ℕ → SGraph ℕ
  | 0 => loopPt
  | n + 1 => dprod X (powG X n)

/-- The categorical product of a list of graphs. -/
def prodList : List (SGraph ℕ) → SGraph ℕ
  | [] => loopPt
  | X :: l => dprod X (prodList l)

/-- The graph of the monomial `x^u = ∏_j x_j^{u_j}`, with `x_j` read as `T j`. -/
noncomputable def mono {σ : Type} [Fintype σ] (T : σ → SGraph ℕ) (u : σ →₀ ℕ) : SGraph ℕ :=
  prodList (Finset.univ.toList.map fun j => powG (T j) (u j))

/-- `Y ⊔ n · X`. -/
def addCopies (X : SGraph ℕ) : ℕ → SGraph ℕ → SGraph ℕ
  | 0, Y => Y
  | n + 1, Y => dunion (addCopies X n Y) X

/-- `Y ⊔ ⨆_{(n, X) ∈ l} n · X`. -/
def addTerms (Y : SGraph ℕ) : List (ℕ × SGraph ℕ) → SGraph ℕ
  | [] => Y
  | (n, X) :: l => addCopies X n (addTerms Y l)

/-- `Y ⊔ X_q` where `X_q` is the graph of the polynomial `q = ∑_{u ∈ s} a(u) x^u` with natural
coefficients (sum = disjoint union, product = categorical product, `x_j ↦ T j`). Since
`SGraph`s are non-empty, the graph `X_q` (which may be empty, e.g. for `q = 0`) is not formed on
its own but its components are added to the non-empty graph `Y`. -/
noncomputable def addPoly {σ : Type} [Fintype σ] (Y : SGraph ℕ) (T : σ → SGraph ℕ)
    (s : Finset (σ →₀ ℕ)) (a : (σ →₀ ℕ) → ℕ) : SGraph ℕ :=
  addTerms Y (s.toList.map fun u => (a u, mono T u))

/-! ### `{0,1}`-graphs -/

theorem ZO_toNat (X : SGraph Boolean) : ZO (toNat X) := by
  intro u v
  show (if X.π u v = 1 then 1 else 0) ≤ 1
  split_ifs <;> omega

theorem ZO_dunion {X Y : SGraph ℕ} (hX : ZO X) (hY : ZO Y) : ZO (dunion X Y) := by
  rintro (a | a) (b | b)
  · exact hX a b
  · exact Nat.zero_le 1
  · exact Nat.zero_le 1
  · exact hY a b

theorem ZO_dprod {X Y : SGraph ℕ} (hX : ZO X) (hY : ZO Y) : ZO (dprod X Y) :=
  fun u v => (Nat.mul_le_mul (hX u.1 v.1) (hY u.2 v.2)).trans (le_of_eq (one_mul 1))

theorem ZO_loopPt : ZO loopPt := fun _ _ => le_refl 1

theorem ZO_indSub (F : Pattern) (S : Set F.V) (hS : S.Nonempty) : ZO (indSub F S hS) := by
  intro u v
  unfold indSub
  dsimp only
  split_ifs <;> omega

theorem ZO_powG {X : SGraph ℕ} (hX : ZO X) (n : ℕ) : ZO (powG X n) := by
  induction n with
  | zero => exact ZO_loopPt
  | succ n ih => exact ZO_dprod hX ih

theorem ZO_prodList (l : List (SGraph ℕ)) (hl : ∀ X ∈ l, ZO X) : ZO (prodList l) := by
  induction l with
  | nil => exact ZO_loopPt
  | cons X l ih =>
    exact ZO_dprod (hl X List.mem_cons_self) (ih fun Y hY => hl Y (List.mem_cons_of_mem _ hY))

theorem ZO_mono {σ : Type} [Fintype σ] {T : σ → SGraph ℕ} (hT : ∀ j, ZO (T j)) (u : σ →₀ ℕ) :
    ZO (mono T u) := by
  refine ZO_prodList _ fun X hX => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hX
  exact ZO_powG (hT j) _

theorem ZO_addCopies {X Y : SGraph ℕ} (hX : ZO X) (hY : ZO Y) (n : ℕ) : ZO (addCopies X n Y) := by
  induction n with
  | zero => exact hY
  | succ n ih => exact ZO_dunion ih hX

theorem ZO_addPoly {σ : Type} [Fintype σ] {Y : SGraph ℕ} {T : σ → SGraph ℕ} (hY : ZO Y)
    (hT : ∀ j, ZO (T j)) (s : Finset (σ →₀ ℕ)) (a : (σ →₀ ℕ) → ℕ) : ZO (addPoly Y T s a) := by
  unfold addPoly
  induction s.toList with
  | nil => exact hY
  | cons u l ih => exact ZO_addCopies (ZO_mono hT u) ih _

open Classical in
theorem indSub_weight_ne_zero (F : Pattern) (S : Set F.V) (hS : S.Nonempty) {α : Type}
    (f : α → (indSub F S hS).V) (e : Sym2 α) :
    (indSub F S hS).weight (Sym2.map f e) ≠ 0 ↔ Sym2.map (fun x => (f x).1) e ∈ F.edges := by
  induction e using Sym2.ind with
  | h a b =>
    show (if s((f a).1, (f b).1) ∈ F.edges then 1 else 0) ≠ 0 ↔ s((f a).1, (f b).1) ∈ F.edges
    split_ifs with h
    · simpa using h
    · simpa using h

/-- For a `{0,1}`-graph `X`, `hom_ℕ(F, X)` is the number of homomorphisms `F → X`. -/
theorem hom_ZO (F : Pattern) {X : SGraph ℕ} (hX : ZO X) :
    hom F X = Nat.card {f : F.V → X.V // ∀ e ∈ F.edges, X.weight (Sym2.map f e) ≠ 0} := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite X.V
  rw [hom_eq_sum, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold mapValue
  split_ifs with h
  · apply Multiset.prod_eq_one
    intro x hx
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hx
    have h1 := h e he
    have h2 : X.weight (Sym2.map f e) ≤ 1 := by
      generalize Sym2.map f e = z
      induction z using Sym2.ind with
      | h a b => exact hX a b
    omega
  · push Not at h
    obtain ⟨e, he, h0⟩ := h
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨e, he, h0⟩)

/-! ### Homomorphisms between `ℕ`-graphs -/

/-- A homomorphism of `ℕ`-graphs: edges of nonzero weight go to edges of nonzero weight. -/
def NMap (X Y : SGraph ℕ) : Prop :=
  ∃ φ : X.V → Y.V, ∀ u v, X.π u v ≠ 0 → Y.π (φ u) (φ v) ≠ 0

theorem NMap.refl (X : SGraph ℕ) : NMap X X := ⟨id, fun _ _ h => h⟩

theorem NMap.trans {X Y Z : SGraph ℕ} (h₁ : NMap X Y) (h₂ : NMap Y Z) : NMap X Z := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  exact ⟨ψ ∘ φ, fun u v h => hψ _ _ (hφ u v h)⟩

theorem NMap.dprod_left {X Y : SGraph ℕ} (Z : SGraph ℕ) (h : NMap X Y) : NMap (dprod X Z) Y := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun p => φ p.1, fun u v huv => hφ _ _ ?_⟩
  change X.π u.1 v.1 * Z.π u.2 v.2 ≠ 0 at huv
  exact left_ne_zero_of_mul huv

theorem NMap.dprod_right {X Y : SGraph ℕ} (Z : SGraph ℕ) (h : NMap X Y) : NMap (dprod Z X) Y := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun p => φ p.2, fun u v huv => hφ _ _ ?_⟩
  change Z.π u.1 v.1 * X.π u.2 v.2 ≠ 0 at huv
  exact right_ne_zero_of_mul huv

theorem NMap.sum_elim {X Y Z : SGraph ℕ} (h₁ : NMap X Y) (h₂ : NMap Z Y) :
    NMap (dunion X Z) Y := by
  obtain ⟨φ, hφ⟩ := h₁
  obtain ⟨ψ, hψ⟩ := h₂
  refine ⟨Sum.elim φ ψ, ?_⟩
  rintro (a | a) (b | b) h
  · exact hφ a b h
  · exact absurd rfl h
  · exact absurd rfl h
  · exact hψ a b h

theorem NMap.inl (X Z : SGraph ℕ) : NMap X (dunion X Z) := ⟨Sum.inl, fun _ _ h => h⟩

theorem hom_ne_zero_of_NMap {X Y : SGraph ℕ} (h : NMap X Y) (F : Pattern) (hX : hom F X ≠ 0) :
    hom F Y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨f, hf⟩ := (hom_ne_zero_iff F X).1 hX
  refine (hom_ne_zero_iff F Y).2 ⟨φ ∘ f, fun e he => ?_⟩
  have := hf e he
  rw [← Sym2.map_map]
  generalize Sym2.map f e = z at this ⊢
  induction z using Sym2.ind with
  | h a b => exact hφ a b this

/-- Homomorphically equivalent `ℕ`-graphs have `≡^𝔹`-equivalent Boolean images. -/
theorem homEquiv_of_NMap {X Y : SGraph ℕ} (h₁ : NMap X Y) (h₂ : NMap Y X) :
    HomEquiv Boolean (X.map (Nat.castRingHom Boolean)) (Y.map (Nat.castRingHom Boolean)) := by
  intro F _
  rw [hom_map_cast, hom_map_cast]
  exact cast_eq_of_iff ⟨fun hx => by_contra fun hy => hom_ne_zero_of_NMap h₂ F hy hx,
    fun hy => by_contra fun hx => hom_ne_zero_of_NMap h₁ F hx hy⟩

/-- An induced subgraph of a pattern graph `F` maps into every graph that `F` maps into. -/
theorem NMap_indSub {F : Pattern} {S : Set F.V} {hS : S.Nonempty} {Y : SGraph ℕ}
    (h : hom F Y ≠ 0) : NMap (indSub F S hS) Y := by
  obtain ⟨f, hf⟩ := (hom_ne_zero_iff F Y).1 h
  refine ⟨fun u => f u.1, fun u v huv => ?_⟩
  exact hf _ ((indSub_weight_ne_zero F S hS id s(u, v)).1 huv)

theorem hom_indSub_univ_ne_zero (F : Pattern) :
    hom F (indSub F Set.univ Set.univ_nonempty) ≠ 0 := by
  refine (hom_ne_zero_iff _ _).2 ⟨fun v => ⟨v, Set.mem_univ v⟩, fun e he => ?_⟩
  exact (indSub_weight_ne_zero F _ _ _ e).2 (by simpa using he)

/-! ## [Cat+24, Proposition 2.1] -/

theorem hom_dprod {S : Type} [CommSemiring S] (F : Pattern) (X Y : SGraph S) :
    hom F (dprod X Y) = hom F X * hom F Y := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite X.V
  have := Fintype.ofFinite Y.V
  let : Fintype (dprod X Y).V := inferInstanceAs (Fintype (X.V × Y.V))
  rw [hom_eq_sum, hom_eq_sum, hom_eq_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow F.V (fun _ => X.V) (fun _ => Y.V))
    (fun f => mapValue F (dprod X Y) f) (fun p => mapValue F X p.1 * mapValue F Y p.2)
    (fun f => ?_)
  unfold mapValue
  rw [← Multiset.prod_map_mul]
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h a b => rfl

theorem hom_loopPt (F : Pattern) : hom F loopPt = 1 := by
  classical
  have := Fintype.ofFinite F.V
  have : Fintype loopPt.V := inferInstanceAs (Fintype Unit)
  have : Unique (F.V → loopPt.V) := inferInstanceAs (Unique (F.V → Unit))
  rw [hom_eq_sum, Fintype.sum_unique]
  unfold mapValue
  apply Multiset.prod_eq_one
  intro x hx
  obtain ⟨e, _, rfl⟩ := Multiset.mem_map.1 hx
  induction e using Sym2.ind with
  | h a b => rfl

/-- For a connected pattern, a map into a disjoint union that is not contained in one side
has value `0`. -/
theorem mapValue_dunion_eq_zero (F : Pattern) (hF : F.Connected) (X Y : SGraph ℕ)
    (f : F.V → (dunion X Y).V) (hl : ∃ u, (f u).isLeft) (hr : ∃ v, ¬ (f v).isLeft) :
    mapValue F (dunion X Y) f = 0 := by
  obtain ⟨u, hu⟩ := hl
  obtain ⟨v, hv⟩ := hr
  obtain ⟨p⟩ := hF.preconnected u v
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | (f x).isLeft} hu hv
  have hadj := d.adj
  simp only [Pattern.underlying, SimpleGraph.fromRel_adj] at hadj
  have hmem : s(d.fst, d.snd) ∈ F.edges := by
    rcases hadj.2 with h | h
    · exact h
    · rw [Sym2.eq_swap]; exact h
  unfold mapValue
  apply Multiset.prod_eq_zero
  refine Multiset.mem_map.2 ⟨_, hmem, ?_⟩
  simp only [Set.mem_ofPred_eq] at hd1 hd2
  show (dunion X Y).π (f d.fst) (f d.snd) = 0
  rcases h1 : f d.fst with a | a <;> rcases h2 : f d.snd with b | b <;>
    simp_all [dunion]

theorem hom_dunion (F : Pattern) (hF : F.Connected) (X Y : SGraph ℕ) :
    hom F (dunion X Y) = hom F X + hom F Y := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite X.V
  have := Fintype.ofFinite Y.V
  have : Fintype (dunion X Y).V := inferInstanceAs (Fintype (X.V ⊕ Y.V))
  obtain ⟨w⟩ := (inferInstance : Nonempty F.V)
  let iL : (F.V → X.V) → (F.V → (dunion X Y).V) := fun g => Sum.inl ∘ g
  let iR : (F.V → Y.V) → (F.V → (dunion X Y).V) := fun g => Sum.inr ∘ g
  have hiL : Function.Injective iL := fun g g' h => funext fun x =>
    Sum.inl_injective (congrFun h x)
  have hiR : Function.Injective iR := fun g g' h => funext fun x =>
    Sum.inr_injective (congrFun h x)
  have hdisj : Disjoint (Finset.univ.image iL) (Finset.univ.image iR) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hf
    obtain ⟨g', -, hg'⟩ := Finset.mem_image.1 hf'
    exact Sum.inr_ne_inl (congrFun hg' w)
  have hL : ∀ g, mapValue F (dunion X Y) (iL g) = mapValue F X g := by
    intro g
    unfold mapValue
    congr 1
    refine Multiset.map_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => rfl
  have hR : ∀ g, mapValue F (dunion X Y) (iR g) = mapValue F Y g := by
    intro g
    unfold mapValue
    congr 1
    refine Multiset.map_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | h a b => rfl
  rw [hom_eq_sum, hom_eq_sum, hom_eq_sum]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image iL ∪ Finset.univ.image iR)),
    Finset.sum_union hdisj, Finset.sum_image (fun g _ g' _ h => hiL h),
    Finset.sum_image (fun g _ g' _ h => hiR h)]
  · simp only [hL, hR]
  · intro f _ hf
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists] at hf
    apply mapValue_dunion_eq_zero F hF X Y f
    · by_contra h
      have h' : ∀ x, ∃ b, f x = Sum.inr b := by
        intro x
        cases hx : f x with
        | inl a => exact absurd ⟨x, by simp [hx]⟩ h
        | inr b => exact ⟨b, rfl⟩
      choose g hg using h'
      exact hf.2 g (funext fun x => (hg x).symm)
    · by_contra h
      have h' : ∀ x, ∃ a, f x = Sum.inl a := by
        intro x
        cases hx : f x with
        | inl a => exact ⟨a, rfl⟩
        | inr b => exact absurd ⟨x, by simp [hx]⟩ h
      choose g hg using h'
      exact hf.1 g (funext fun x => (hg x).symm)

/-! ## [Cat+24, Lemma 5.5]: graphs of polynomials

Part (2): counts from a connected pattern into the graph of a polynomial are the polynomial
evaluated at the counts into the `T j` (by Prop 2.1). Part (1): the graph of a polynomial with
constant term `0` maps into every graph that all `T j` map into. -/

theorem hom_powG (F : Pattern) (X : SGraph ℕ) (n : ℕ) : hom F (powG X n) = hom F X ^ n := by
  induction n with
  | zero => exact hom_loopPt F
  | succ n ih => show hom F (dprod X (powG X n)) = _; rw [hom_dprod, ih, pow_succ']

theorem hom_prodList (F : Pattern) (l : List (SGraph ℕ)) :
    hom F (prodList l) = (l.map (hom F)).prod := by
  induction l with
  | nil => exact hom_loopPt F
  | cons X l ih =>
    show hom F (dprod X (prodList l)) = _
    rw [hom_dprod, ih, List.map_cons, List.prod_cons]

theorem hom_mono (F : Pattern) {σ : Type} [Fintype σ] (T : σ → SGraph ℕ) (u : σ →₀ ℕ) :
    hom F (mono T u) = ∏ j, hom F (T j) ^ u j := by
  rw [mono, hom_prodList, List.map_map]
  rw [← Finset.prod_map_toList]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  exact hom_powG F _ _

theorem hom_addCopies (F : Pattern) (hF : F.Connected) (X Y : SGraph ℕ) (n : ℕ) :
    hom F (addCopies X n Y) = hom F Y + n * hom F X := by
  induction n with
  | zero => simp [addCopies]
  | succ n ih =>
    show hom F (dunion (addCopies X n Y) X) = _
    rw [hom_dunion F hF, ih]
    ring

theorem hom_addPoly (F : Pattern) (hF : F.Connected) {σ : Type} [Fintype σ] (Y : SGraph ℕ)
    (T : σ → SGraph ℕ) (s : Finset (σ →₀ ℕ)) (a : (σ →₀ ℕ) → ℕ) :
    hom F (addPoly Y T s a) = hom F Y + ∑ u ∈ s, a u * ∏ j, hom F (T j) ^ u j := by
  rw [addPoly, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp [addTerms]
  | cons u l ih =>
    show hom F (addCopies (mono T u) (a u) (addTerms Y _)) = _
    rw [hom_addCopies F hF, ih, hom_mono, List.map_cons, List.sum_cons]
    ring

theorem NMap_powG {X Y : SGraph ℕ} (h : NMap X Y) (n : ℕ) (hn : n ≠ 0) : NMap (powG X n) Y := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  exact NMap.dprod_left _ h

theorem NMap_prodList {Y : SGraph ℕ} (l : List (SGraph ℕ)) (h : ∃ X ∈ l, NMap X Y) :
    NMap (prodList l) Y := by
  induction l with
  | nil => simp at h
  | cons X l ih =>
    obtain ⟨Z, hZ, hZY⟩ := h
    rcases List.mem_cons.1 hZ with rfl | hZ
    · exact NMap.dprod_left _ hZY
    · exact NMap.dprod_right _ (ih ⟨Z, hZ, hZY⟩)

theorem NMap_mono {σ : Type} [Fintype σ] {T : σ → SGraph ℕ} {Y : SGraph ℕ}
    (hT : ∀ j, NMap (T j) Y) (u : σ →₀ ℕ) (hu : u ≠ 0) : NMap (mono T u) Y := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 hu
  refine NMap_prodList _ ⟨_, List.mem_map.2 ⟨j, Finset.mem_toList.2 (Finset.mem_univ j), rfl⟩,
    NMap_powG (hT j) _ hj⟩

theorem NMap_addCopies {X Y Z : SGraph ℕ} (hX : NMap X Z) (hY : NMap Y Z) (n : ℕ) :
    NMap (addCopies X n Y) Z := by
  induction n with
  | zero => exact hY
  | succ n ih => exact NMap.sum_elim ih hX

theorem NMap_base_addCopies (X Y : SGraph ℕ) (n : ℕ) : NMap Y (addCopies X n Y) := by
  induction n with
  | zero => exact NMap.refl Y
  | succ n ih => exact ih.trans (NMap.inl _ _)

theorem NMap_addTerms {Y Z : SGraph ℕ} (hY : NMap Y Z) (l : List (ℕ × SGraph ℕ))
    (hl : ∀ q ∈ l, NMap q.2 Z) : NMap (addTerms Y l) Z := by
  induction l with
  | nil => exact hY
  | cons q l ih =>
    obtain ⟨m, X⟩ := q
    exact NMap_addCopies (hl _ List.mem_cons_self)
      (ih fun r hr => hl r (List.mem_cons_of_mem _ hr)) _

theorem NMap_addPoly {σ : Type} [Fintype σ] {Y Z : SGraph ℕ} {T : σ → SGraph ℕ}
    (hT : ∀ j, NMap (T j) Z) (hY : NMap Y Z) (s : Finset (σ →₀ ℕ)) (hs : ∀ u ∈ s, u ≠ 0)
    (a : (σ →₀ ℕ) → ℕ) : NMap (addPoly Y T s a) Z := by
  refine NMap_addTerms hY _ fun q hq => ?_
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hq
  exact NMap_mono hT u (hs u (Finset.mem_toList.1 hu))

theorem NMap_base_addPoly {σ : Type} [Fintype σ] (Y : SGraph ℕ) (T : σ → SGraph ℕ)
    (s : Finset (σ →₀ ℕ)) (a : (σ →₀ ℕ) → ℕ) : NMap Y (addPoly Y T s a) := by
  unfold addPoly
  induction s.toList with
  | nil => exact NMap.refl Y
  | cons u l ih => exact ih.trans (NMap_base_addCopies _ _ _)

/-! ## [Cat+24, Lemma 5.4] (after Lovász)

If there is no surjective homomorphism `F → F'`, some induced subgraph `F'[S]` of `F'` has
`hom(F, F'[S]) ≠ hom(F', F'[S])`. [Cat+24] compare the numbers of surjective homomorphisms via
the inclusion–exclusion formula `sur(G, F') = ∑_S (-1)^{n-|S|} hom^S(G, F')`; we carry out the same
Möbius inversion as an induction on `S`, using `hom^S = ∑_{T ⊆ S} sur^T`. -/

/-- A homomorphism of pattern graphs that is surjective on vertices. -/
def SurjHom (F F' : Pattern) : Prop :=
  ∃ f : F.V → F'.V, Function.Surjective f ∧ ∀ e ∈ F.edges, Sym2.map f e ∈ F'.edges

section Lovasz

variable {G F' : Pattern} [Fintype G.V] [DecidableEq G.V] [Fintype F'.V] [DecidableEq F'.V]

variable (G F') in
/-- `hom^S(G, F')`: the homomorphisms `G → F'` with image contained in `S`. -/
def homIn (S : Finset F'.V) : Finset (G.V → F'.V) :=
  Finset.univ.filter fun f => Finset.univ.image f ⊆ S ∧ ∀ e ∈ G.edges, Sym2.map f e ∈ F'.edges

variable (G F') in
/-- `sur^S(G, F')`: the homomorphisms `G → F'` with image exactly `S`. -/
def surOn (S : Finset F'.V) : Finset (G.V → F'.V) :=
  Finset.univ.filter fun f => Finset.univ.image f = S ∧ ∀ e ∈ G.edges, Sym2.map f e ∈ F'.edges

theorem homIn_card_eq_sum (S : Finset F'.V) :
    (homIn G F' S).card = ∑ T ∈ S.powerset, (surOn G F' T).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => Finset.univ.image f) (t := S.powerset)]
  · refine Finset.sum_congr rfl fun T hT => ?_
    congr 1
    ext f
    simp only [homIn, surOn, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨-, h⟩, rfl⟩
      exact ⟨rfl, h⟩
    · rintro ⟨rfl, h⟩
      exact ⟨⟨Finset.mem_powerset.1 hT, h⟩, rfl⟩
  · intro f hf
    simp only [homIn, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hf
    exact Finset.mem_powerset.2 hf.1

theorem homIn_empty : homIn G F' ∅ = ∅ := by
  ext f
  simp only [homIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_empty,
    Finset.image_eq_empty, Finset.notMem_empty, iff_false, not_and]
  intro h
  exact absurd h Finset.univ_nonempty.ne_empty

theorem surOn_card_eq {G₂ : Pattern} [Fintype G₂.V] [DecidableEq G₂.V]
    (h : ∀ S : Finset F'.V, (homIn G F' S).card = (homIn G₂ F' S).card) (T : Finset F'.V) :
    (surOn G F' T).card = (surOn G₂ F' T).card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    have h1 := homIn_card_eq_sum (G := G) (F' := F') T
    have h2 := homIn_card_eq_sum (G := G₂) (F' := F') T
    rw [← Finset.add_sum_erase _ _ (Finset.mem_powerset_self T)] at h1 h2
    have hrest : ∑ U ∈ T.powerset.erase T, (surOn G F' U).card =
        ∑ U ∈ T.powerset.erase T, (surOn G₂ F' U).card :=
      Finset.sum_congr rfl fun U hU => ih U (Finset.ssubset_iff_subset_ne.2
        ⟨Finset.mem_powerset.1 (Finset.mem_of_mem_erase hU), Finset.ne_of_mem_erase hU⟩)
    have := h T
    omega

/-- `hom(G, F'[S]) = |hom^S(G, F')|`. -/
theorem hom_indSub (S : Finset F'.V) (hS : (↑S : Set F'.V).Nonempty) :
    hom G (indSub F' ↑S hS) = (homIn G F' S).card := by
  rw [hom_ZO G (ZO_indSub _ _ _), ← Nat.card_eq_finsetCard]
  refine Nat.card_congr
    { toFun := fun g => ⟨fun v => (g.1 v).1, ?_⟩
      invFun := fun f => ⟨fun v => ⟨f.1 v, ?_⟩, ?_⟩
      left_inv := fun g => rfl
      right_inv := fun f => rfl }
  · have hg := g.2
    simp only [homIn, Finset.mem_filter, Finset.mem_univ, true_and, Finset.image_subset_iff]
    exact ⟨fun v _ => (g.1 v).2, fun e he => (indSub_weight_ne_zero F' _ hS g.1 e).1 (hg e he)⟩
  · have hf := f.2
    simp only [homIn, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.image_subset_iff] at hf
    exact Finset.mem_coe.2 (hf.1 v (by simp))
  · have hf := f.2
    simp only [homIn, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    intro e he
    exact (indSub_weight_ne_zero F' _ hS _ e).2 (hf.2 e he)

end Lovasz

/-- **[Cat+24, Lemma 5.4]**. -/
theorem lemma_5_4 (F F' : Pattern) (h : ¬ SurjHom F F') :
    ∃ S : Set F'.V, ∃ hS : S.Nonempty, hom F (indSub F' S hS) ≠ hom F' (indSub F' S hS) := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite F'.V
  by_contra hall
  push Not at hall
  have hcnt : ∀ S : Finset F'.V, (homIn F F' S).card = (homIn F' F' S).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [homIn_empty]
    · have := hall (↑S) (Finset.coe_nonempty.2 hS)
      rwa [hom_indSub, hom_indSub] at this
  have hsur := surOn_card_eq hcnt Finset.univ
  have hid : id ∈ surOn F' F' Finset.univ := by
    simp [surOn, Finset.image_id]
  obtain ⟨f, hf⟩ : (surOn F F' Finset.univ).Nonempty := by
    rw [← Finset.card_pos, hsur]
    exact Finset.card_pos.2 ⟨id, hid⟩
  simp only [surOn, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  refine h ⟨f, fun y => ?_, hf.2⟩
  have hy : y ∈ Finset.univ.image f := hf.1 ▸ Finset.mem_univ y
  obtain ⟨x, -, hx⟩ := Finset.mem_image.1 hy
  exact ⟨x, hx⟩

/-- Patterns with surjective homomorphisms in both directions have equal counts into every
`{0,1}`-graph (they are isomorphic up to edge multiplicities). This is where [Cat+24] use that the
patterns are pairwise non-isomorphic. -/
theorem hom_eq_of_surjHom {F F' : Pattern} (h₁ : SurjHom F F') (h₂ : SurjHom F' F)
    (X : SGraph ℕ) (hX : ZO X) : hom F X = hom F' X := by
  classical
  obtain ⟨f, hfs, hfe⟩ := h₁
  obtain ⟨f', hf's, hf'e⟩ := h₂
  have hfb : Function.Bijective f :=
    hfs.bijective_of_nat_card_le (Nat.card_le_card_of_surjective f' hf's)
  have hf'b : Function.Bijective f' :=
    hf's.bijective_of_nat_card_le (Nat.card_le_card_of_surjective f hfs)
  -- The edge sets correspond under `f`.
  have himg : F.edges.toFinset.image (Sym2.map f) = F'.edges.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro e' he'
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 he'
      exact Multiset.mem_toFinset.2 (hfe e (Multiset.mem_toFinset.1 he))
    · rw [Finset.card_image_of_injective _ (Sym2.map.injective hfb.1)]
      calc F'.edges.toFinset.card
          = (F'.edges.toFinset.image (Sym2.map f')).card :=
            (Finset.card_image_of_injective _ (Sym2.map.injective hf'b.1)).symm
        _ ≤ F.edges.toFinset.card := Finset.card_le_card fun e he => by
            obtain ⟨e', he', rfl⟩ := Finset.mem_image.1 he
            exact Multiset.mem_toFinset.2 (hf'e e' (Multiset.mem_toFinset.1 he'))
  rw [hom_ZO F hX, hom_ZO F' hX]
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv
    ((Equiv.ofBijective f hfb).symm.arrowCongr (Equiv.refl X.V)) fun g => ?_)
  change (∀ e ∈ F'.edges, X.weight (Sym2.map g e) ≠ 0) ↔
    ∀ e ∈ F.edges, X.weight (Sym2.map (g ∘ f) e) ≠ 0
  constructor
  · intro hg e he
    rw [← Sym2.map_map]
    exact hg _ (hfe e he)
  · intro hg e' he'
    have : e' ∈ F.edges.toFinset.image (Sym2.map f) := himg ▸ Multiset.mem_toFinset.2 he'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 this
    rw [Sym2.map_map]
    exact hg e (Multiset.mem_toFinset.1 he)

/-! ## [Cat+24, Lemma 5.3]

Instance used here: the points are a finite set `P ⊆ ℕ^σ` of non-zero vectors (condition (1)),
pairwise distinct (so condition (2) holds automatically). We obtain `c ≥ 1` such that every
`c · b` (`b : P → ℤ`) is interpolated by an integer polynomial with constant term `0`; this is the
statement of [Cat+24] ("every `b'` with entries divisible by `c`"), with `b' = c · b`. -/

/-- [Cat+24, proof of Lemma 5.3]: some `ℕ`-combination `u = ∑_j a_j t_j` of the coordinate vectors
has pairwise distinct positive entries. Built coordinate by coordinate as `v = d · t_j + u` with
`d` large. -/
theorem exists_separating_comb {σ : Type} [Fintype σ] [DecidableEq σ] (P : Finset (σ → ℕ))
    (hP : ∀ x ∈ P, x ≠ 0) :
    ∃ a : σ → ℕ, (∀ x ∈ P, 0 < ∑ j, a j * x j) ∧
      ∀ x ∈ P, ∀ y ∈ P, ∑ j, a j * x j = ∑ j, a j * y j → x = y := by
  suffices h : ∀ J : Finset σ, ∃ a : σ → ℕ,
      (∀ x ∈ P, (∃ j ∈ J, x j ≠ 0) → 0 < ∑ j, a j * x j) ∧
      (∀ x ∈ P, ∀ y ∈ P, (∃ j ∈ J, x j ≠ y j) → ∑ j, a j * x j ≠ ∑ j, a j * y j) by
    obtain ⟨a, h1, h2⟩ := h Finset.univ
    refine ⟨a, fun x hx => h1 x hx ?_, fun x hx y hy hxy => ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 (hP x hx)
      exact ⟨j, Finset.mem_univ j, hj⟩
    · by_contra hne
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
      exact h2 x hx y hy ⟨j, Finset.mem_univ j, hj⟩ hxy
  intro J
  induction J using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert j J _ ih =>
    obtain ⟨a, h1, h2⟩ := ih
    set u : (σ → ℕ) → ℕ := fun x => ∑ l, a l * x l with hu
    set d := 1 + ∑ x ∈ P, u x with hd
    have hlt : ∀ x ∈ P, u x < d := fun x hx => by
      have := Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) hx
      omega
    have hsum : ∀ x, ∑ l, (a + Pi.single j d : σ → ℕ) l * x l = u x + d * x j := by
      intro x
      simp [hu, add_mul, Finset.sum_add_distrib, Pi.single_apply]
    refine ⟨a + Pi.single j d, fun x hx hxJ => ?_, fun x hx y hy hxy => ?_⟩
    · rw [hsum]
      obtain ⟨l, hl, hxl⟩ := hxJ
      rcases Finset.mem_insert.1 hl with hlj | hl
      · rw [hlj] at hxl
        have : 0 < d * x j := Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hxl)
        omega
      · have := h1 x hx ⟨l, hl, hxl⟩
        change 0 < u x at this
        omega
    · rw [hsum, hsum]
      intro heq
      have hd0 : 0 < d := by omega
      by_cases hj : x j = y j
      · obtain ⟨l, hl, hxyl⟩ := hxy
        rcases Finset.mem_insert.1 hl with hlj | hl
        · exact hxyl (hlj ▸ hj)
        · rw [hj] at heq
          exact h2 x hx y hy ⟨l, hl, hxyl⟩ (by change u x = u y; omega)
      · apply hj
        have e1 : (u x + d * x j) / d = x j := by
          rw [Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt (hlt x hx), zero_add]
        have e2 : (u y + d * y j) / d = y j := by
          rw [Nat.add_mul_div_left _ _ hd0, Nat.div_eq_of_lt (hlt y hy), zero_add]
        rw [← e1, ← e2, heq]

/-- **[Cat+24, Lemma 5.3]** (instance used here). -/
theorem lemma_5_3 {σ : Type} [Fintype σ] [DecidableEq σ] (P : Finset (σ → ℕ))
    (hP : ∀ x ∈ P, x ≠ 0) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ b : (σ → ℕ) → ℤ, ∃ p : MvPolynomial σ ℤ,
      MvPolynomial.constantCoeff p = 0 ∧
      ∀ x ∈ P, MvPolynomial.eval (fun j => (x j : ℤ)) p = c * b x := by
  obtain ⟨a, hpos, hinj⟩ := exists_separating_comb P hP
  set n := P.card
  let e : Fin n ≃ P := P.equivFin.symm
  -- `u = ∑_j a_j t_j` evaluated at the points, as integers.
  let v : Fin n → ℤ := fun i => ((∑ j, a j * (e i).1 j : ℕ) : ℤ)
  have hvinj : Function.Injective v := by
    intro i i' h
    simp only [v] at h
    have := hinj _ (e i).2 _ (e i').2 (by exact_mod_cast h)
    exact e.injective (Subtype.ext this)
  have hvne : ∀ i, v i ≠ 0 := fun i => by
    have := hpos _ (e i).2
    simp only [v]
    omega
  -- The matrix with rows `u^1, …, u^n` (as columns indexed by the points).
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i m => v i ^ (m.1 + 1)
  have hM : M = Matrix.diagonal v * Matrix.vandermonde v := by
    ext i m
    simp [M, Matrix.diagonal_mul, Matrix.vandermonde_apply, pow_succ']
  have hdet : M.det ≠ 0 := by
    rw [hM, Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hvne i)
      (Matrix.det_vandermonde_ne_zero_iff.2 hvinj)
  refine ⟨M.det.natAbs, Int.natAbs_pos.2 hdet, fun b => ?_⟩
  let b' : Fin n → ℤ := fun i => b (e i).1
  -- Coefficients `e_m` with `∑_m e_m u^m = |det M| · b`, via the adjugate.
  let w : Fin n → ℤ := M.det.sign • M.adjugate.mulVec b'
  have hw : M.mulVec w = (M.det.natAbs : ℤ) • b' := by
    simp only [w, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, Int.sign_mul_self]
  -- `y = ∑_j a_j x_j`, `p = ∑_m e_m y^(m+1)`.
  let y : MvPolynomial σ ℤ := ∑ j, MvPolynomial.C (a j : ℤ) * MvPolynomial.X j
  refine ⟨∑ m : Fin n, MvPolynomial.C (w m) * y ^ (m.1 + 1), ?_, fun x hx => ?_⟩
  · simp [y, map_sum]
  · obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
    have hrow := congrFun hw i
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      b'] at hrow
    rw [hi] at hrow
    have hvi : v i = ∑ j, (a j : ℤ) * (x j : ℤ) := by
      simp only [v, hi]
      push_cast
      rfl
    rw [← hrow]
    simp only [y, map_sum, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
    rw [hvi]
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _

/-! ## The tuple `𝓗` ([Cat+24], proof of Theorem 5.2) -/

section Construction

variable {k : ℕ} (F : Fin k → Pattern) (I : Finset (Fin k))

/-- The index set of `𝓗`: (i) `F_i` for each `i ∈ I`, and (ii) one witness of Lemma 5.4 for
each pair `i, i' ∈ I` without a surjective homomorphism `F_i → F_i'`. -/
abbrev Idx : Type := I ⊕ {p : I × I // ¬ SurjHom (F p.1) (F p.2)}

/-- The vertex set of the Lemma 5.4 witness. -/
noncomputable def lovaszSet {F₁ F₂ : Pattern} (h : ¬ SurjHom F₁ F₂) : Set F₂.V :=
  (lemma_5_4 F₁ F₂ h).choose

theorem lovaszSet_nonempty {F₁ F₂ : Pattern} (h : ¬ SurjHom F₁ F₂) : (lovaszSet h).Nonempty :=
  (lemma_5_4 F₁ F₂ h).choose_spec.choose

theorem lovaszSet_spec {F₁ F₂ : Pattern} (h : ¬ SurjHom F₁ F₂) :
    hom F₁ (indSub F₂ (lovaszSet h) (lovaszSet_nonempty h)) ≠
      hom F₂ (indSub F₂ (lovaszSet h) (lovaszSet_nonempty h)) :=
  (lemma_5_4 F₁ F₂ h).choose_spec.choose_spec

/-- The members of `𝓗`, as `{0,1}`-graphs. -/
noncomputable def target : Idx F I → SGraph ℕ
  | .inl i => indSub (F i) Set.univ (Set.univ_nonempty (α := (F i).V))
  | .inr p => indSub (F p.1.2) (lovaszSet p.2) (lovaszSet_nonempty p.2)

theorem ZO_target (j : Idx F I) : ZO (target F I j) := by
  cases j with
  | inl i => exact ZO_indSub _ _ Set.univ_nonempty
  | inr p => exact ZO_indSub _ _ (lovaszSet_nonempty p.2)

/-- Every member of `𝓗` maps into every graph that all `F_i`, `i ∈ I`, map into. -/
theorem NMap_target {Y : SGraph ℕ} (hY : ∀ i ∈ I, hom (F i) Y ≠ 0) (j : Idx F I) :
    NMap (target F I j) Y := by
  cases j with
  | inl i => exact NMap_indSub (hS := Set.univ_nonempty) (hY i i.2)
  | inr p => exact NMap_indSub (hS := lovaszSet_nonempty p.2) (hY p.1.2 p.1.2.2)

theorem hom_target_self {i : Fin k} (hi : i ∈ I) : hom (F i) (target F I (.inl ⟨i, hi⟩)) ≠ 0 :=
  hom_indSub_univ_ne_zero (F i)

/-- Equal counts into all of `𝓗` give a surjective homomorphism (by step (ii)). -/
theorem surjHom_of_target {i i' : Fin k} (hi : i ∈ I) (hi' : i' ∈ I)
    (h : ∀ j, hom (F i) (target F I j) = hom (F i') (target F I j)) : SurjHom (F i) (F i') := by
  by_contra hs
  exact lovaszSet_spec hs (h (.inr ⟨(⟨i, hi⟩, ⟨i', hi'⟩), hs⟩))

end Construction

/--
---
conclusion: Lax190964.BooleanToNatTransfer.exists_nat_graphs
---
Following [Cat+24, proof of Theorem 5.2]: if all counts vanish take `G, H`. Otherwise build the
tuple `𝓗` of patterns mapping into `G` and `H` ([Cat+24, Lemma 5.4]), take the interpolating
polynomial `p` with constant term `0` and `c ≥ 1` of [Cat+24, Lemma 5.3] with
`p(hom(F_i, 𝓗)) = c (hom(F_i, H) - hom(F_i, G))`, split `p = p_A - p_B` and set `G' = A ⊔ c·G`,
`H' = B ⊔ c·H` for the graphs `A, B` of `p_A, p_B` ([Cat+24, Lemma 5.5, Prop 2.1]).
-/
theorem exists_nat_graphs {k : ℕ} (F : Fin k → Pattern) (hF : ∀ i, (F i).Connected)
    (G H : SGraph Boolean) (hGH : ∀ i, hom (F i) G = hom (F i) H) :
    ∃ G' H' : SGraph ℕ, (∀ u v, G'.π u v ≤ 1) ∧ (∀ u v, H'.π u v ≤ 1) ∧
      HomEquiv Boolean (G'.map (Nat.castRingHom Boolean)) G ∧
      HomEquiv Boolean (H'.map (Nat.castRingHom Boolean)) H ∧
      ∀ i, hom (F i) G' = hom (F i) H' := by
  classical
  set g : Fin k → ℕ := fun i => hom (F i) (toNat G) with hg
  set h : Fin k → ℕ := fun i => hom (F i) (toNat H) with hh
  -- `g i = 0 ↔ h i = 0`, by the Boolean hypothesis.
  have hzero : ∀ i, g i = 0 ↔ h i = 0 := by
    intro i
    have := hGH i
    rw [hom_toNat, hom_toNat] at this
    simp only [Nat.coe_castRingHom] at this
    rw [hg, hh]
    simp only
    rw [← bool_natCast, ← bool_natCast, this]
  -- If all Boolean counts are `0`, take `G' = G`, `H' = H`.
  by_cases hall : ∀ i, g i = 0
  · refine ⟨toNat G, toNat H, ZO_toNat G, ZO_toNat H, ?_, ?_, fun i => ?_⟩
    · rw [toNat_map]; exact fun _ _ => rfl
    · rw [toNat_map]; exact fun _ _ => rfl
    · change g i = h i
      rw [hall i, (hzero i).1 (hall i)]
  -- `𝓕′ = (F_i)_{i ∈ I}`: the patterns mapping into `G` and `H`.
  set I : Finset (Fin k) := Finset.univ.filter fun i => g i ≠ 0 with hI
  have hTG : ∀ j, NMap (target F I j) (toNat G) :=
    NMap_target F I fun i hi => (Finset.mem_filter.1 hi).2
  have hTH : ∀ j, NMap (target F I j) (toNat H) :=
    NMap_target F I fun i hi => mt (hzero i).2 (Finset.mem_filter.1 hi).2
  have := Fintype.ofFinite (Idx F I)
  -- `t i = hom_ℕ(F_i, 𝓗)`.
  set t : Fin k → Idx F I → ℕ := fun i j => hom (F i) (target F I j) with ht
  -- Equal vectors `t i = t i'` force equal counts (the `F_i` are then isomorphic up to edge
  -- multiplicities), so the interpolation values below are well defined.
  have hwd : ∀ i ∈ I, ∀ i' ∈ I, t i = t i' → g i = g i' ∧ h i = h i' := by
    intro i hi i' hi' htt
    have s1 := surjHom_of_target F I hi hi' fun j => congrFun htt j
    have s2 := surjHom_of_target F I hi' hi fun j => (congrFun htt j).symm
    exact ⟨hom_eq_of_surjHom s1 s2 _ (ZO_toNat G), hom_eq_of_surjHom s1 s2 _ (ZO_toNat H)⟩
  -- [Cat+24, Lemma 5.3] for the points `t i`, `i ∈ I`.
  obtain ⟨c, hc, hp⟩ := lemma_5_3 (I.image t) (by
    simp only [Finset.mem_image]
    rintro _ ⟨i, hi, rfl⟩ h0
    exact hom_target_self F I hi (congrFun h0 (.inl ⟨i, hi⟩)))
  let b : (Idx F I → ℕ) → ℤ := fun x =>
    if hx : ∃ i ∈ I, t i = x then (h hx.choose : ℤ) - g hx.choose else 0
  obtain ⟨p, hp0, hpv⟩ := hp b
  -- `(⋆)`: `p(hom(F_i, 𝓗)) = c (hom(F_i, H) - hom(F_i, G))` for every `i`.
  have hstar : ∀ i, MvPolynomial.eval (fun j => (t i j : ℤ)) p = c * ((h i : ℤ) - g i) := by
    intro i
    by_cases hi : i ∈ I
    · rw [hpv (t i) (Finset.mem_image_of_mem t hi)]
      have hx : ∃ i' ∈ I, t i' = t i := ⟨i, hi, rfl⟩
      simp only [b, dif_pos hx]
      obtain ⟨h1, h2⟩ := hwd _ hx.choose_spec.1 i hi hx.choose_spec.2
      rw [h1, h2]
    · -- `F_i` maps into no member of `𝓗`, so `t i = 0`, and `p` has constant term `0`.
      have hgi : g i = 0 := by simpa [hI] using hi
      have ht0 : (fun j => (t i j : ℤ)) = 0 := by
        funext j
        have : t i j = 0 := by_contra fun hne => hom_ne_zero_of_NMap (hTG j) (F i) hne hgi
        simp [this]
      rw [ht0, MvPolynomial.eval_zero, hp0, hgi, (hzero i).1 hgi]
      simp
  have hsupp : ∀ u ∈ p.support, u ≠ 0 := by
    rintro u hu rfl
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hu
    exact hu hp0
  -- `G' = A ⊔ c·G` and `H' = B ⊔ c·H`, where `p = p_A - p_B`.
  obtain ⟨n, rfl⟩ : ∃ n, c = n + 1 := ⟨c - 1, by omega⟩
  refine ⟨addPoly (addCopies (toNat G) n (toNat G)) (target F I) p.support
      (fun u => (p.coeff u).toNat),
    addPoly (addCopies (toNat H) n (toNat H)) (target F I) p.support
      (fun u => (-p.coeff u).toNat),
    ZO_addPoly (ZO_addCopies (ZO_toNat G) (ZO_toNat G) n) (ZO_target F I) _ _,
    ZO_addPoly (ZO_addCopies (ZO_toNat H) (ZO_toNat H) n) (ZO_target F I) _ _, ?_, ?_,
    fun i => ?_⟩
  · have key := homEquiv_of_NMap
      (NMap_addPoly hTG (NMap_addCopies (NMap.refl _) (NMap.refl _) n) _ hsupp
        (fun u => (p.coeff u).toNat))
      ((NMap_base_addCopies (toNat G) (toNat G) n).trans (NMap_base_addPoly _ _ _ _))
    rwa [toNat_map] at key
  · have key := homEquiv_of_NMap
      (NMap_addPoly hTH (NMap_addCopies (NMap.refl _) (NMap.refl _) n) _ hsupp
        (fun u => (-p.coeff u).toNat))
      ((NMap_base_addCopies (toNat H) (toNat H) n).trans (NMap_base_addPoly _ _ _ _))
    rwa [toNat_map] at key
  · -- [Cat+24, Lemma 5.5(2)] and `(⋆)`.
    rw [hom_addPoly _ (hF i), hom_addPoly _ (hF i), hom_addCopies _ (hF i),
      hom_addCopies _ (hF i)]
    have hev := hstar i
    rw [MvPolynomial.eval_eq'] at hev
    have key : (∑ u ∈ p.support, ((p.coeff u).toNat : ℤ) * ∏ j, (t i j : ℤ) ^ u j) -
        ∑ u ∈ p.support, ((-p.coeff u).toNat : ℤ) * ∏ j, (t i j : ℤ) ^ u j =
        ∑ u ∈ p.support, p.coeff u * ∏ j, (t i j : ℤ) ^ u j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [← sub_mul, Int.toNat_sub_toNat_neg]
    change g i + n * g i + _ = h i + n * h i + _
    zify
    push_cast at hev ⊢
    simp only [ht] at key hev ⊢
    linear_combination key + hev

end Lax190964Proofs.BooleanToNatTransfer
