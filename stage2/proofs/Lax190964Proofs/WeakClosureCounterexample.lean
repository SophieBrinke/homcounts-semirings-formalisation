import Lax190964.WeakClosureCounterexample
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Sym.Sym2.Finsupp
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.GroupAction.FixedPoints
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Proposition 6.16: the weak closure condition does not suffice

This follows the paper's proof. The patterns are `𝓕 = (F₁, C₅)`, `F₁` a single vertex with
a loop, and `X = {0} × P`, where `P` consists of the non-zero polynomials each of whose
monomials is a product of exactly `5` different variables with a coefficient divisible by
`10`; `𝒞` is the class recognised by `(𝓕, X)`.

* `GC5_closed`: the Boolean class `𝒢_{C₅}` of loop-free, triangle-free graphs containing a
  5-cycle is closed under `≡^𝔹`, i.e. homomorphic equivalence (`bmap_of_homEquiv`). As in
  the paper: loops and triangles of `H` map to loops or triangles of `G`, and the 5-cycle of
  `G` maps to a closed walk of length `5` in `H`, which is a 5-cycle since `H` has no loops
  or triangles (`injective_of_closed_walk`).
* The claim: `map_mem_GC5` (if `hom(𝓕, G) ∈ X` then `h(G) ∈ 𝒢_{C₅}`) and
  `mem_class_of_distinct` (if every edge carries its own variable and `h(G) ∈ 𝒢_{C₅}` then
  `hom(𝓕, G) ∈ X`). In the first part a triangle is excluded by folding `C₅` onto it. The
  paper's wording "a variable has exponent `> 1`, or the degree is `0`" needs the fold to
  be chosen so that the edge traversed three times carries a non-constant monomial: we fold
  in all three rotations (`tripled_zero`), which forces every edge to have only constant
  monomials, and then the folded monomial has degree `0`. In the second part the
  coefficient `10 = |Aut(C₅)|` comes from the free action of the dihedral group `D₅` on the
  contributing maps (Burnside's lemma, `ten_dvd_coeff`).
* `image_eq`: `h(𝒞) = 𝒢_{C₅}` (lifting Boolean graphs with a distinct variable per edge).
* `alg_reduced`: every `p ∈ P` is `hom(C₅, G)` for a disjoint union `G` of copies of `C₅`.
* `(𝓕, h(X))` accepts the Boolean triangle, since `h(X) = {(0, 1)}`, but the triangle is not
  in `h(𝒞)`.

Proposition 2.5 (`hom` commutes with `h`) is not cited by the paper's proof and not used.
-/

namespace Lax190964Proofs.WeakClosureCounterexample

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms
  MvPolynomial

/-! ### The patterns: a loop and the 5-cycle -/

/-- One vertex with one loop. -/
def loopP : Pattern where
  V := Unit
  edges := {s((), ())}

theorem loopP_connected : loopP.Connected :=
  ⟨fun u v => by cases u; cases v; exact SimpleGraph.Reachable.refl _⟩

/-- The 5-cycle `C₅` on `ℤ/5`, with edges `{j, j + 1}`. -/
def C5 : Pattern where
  V := ZMod 5
  edges := (Finset.univ : Finset (ZMod 5)).val.map fun j => s(j, j + 1)

instance : Fintype C5.V := inferInstanceAs (Fintype (ZMod 5))

instance : DecidableEq C5.V := inferInstanceAs (DecidableEq (ZMod 5))

theorem ne_add_one : ∀ x : ZMod 5, x ≠ x + 1 := by decide

theorem C5_connected : C5.Connected := by
  have hadj : ∀ x : ZMod 5, C5.underlying.Adj x (x + 1) := fun x => by
    simp only [Pattern.underlying]
    refine ⟨ne_add_one x, Or.inl ?_⟩
    exact Multiset.mem_map.mpr ⟨x, Finset.mem_univ _, rfl⟩
  have h : ∀ n : ℕ, C5.underlying.Reachable (0 : ZMod 5) (n : ZMod 5) := by
    intro n
    induction n with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ n ih => exact ih.trans (by rw [Nat.cast_succ]; exact (hadj _).reachable)
  refine ⟨fun u v => ?_⟩
  have hu := h (ZMod.val (show ZMod 5 from u))
  have hv := h (ZMod.val (show ZMod 5 from v))
  rw [ZMod.natCast_zmod_val] at hu hv
  exact hu.symm.trans hv

theorem mapValue_loopP {S : Type} [CommSemiring S] (G : SGraph S) (f : loopP.V → G.V) :
    mapValue loopP G f = G.π (f ()) (f ()) := by
  simp [mapValue, loopP, SGraph.weight]
  rfl

theorem hom_loopP {S : Type} [CommSemiring S] (G : SGraph S) [Fintype G.V] :
    hom loopP G = ∑ v : G.V, G.π v v := by
  classical
  let _ : Fintype loopP.V := (inferInstance : Fintype Unit)
  let _ : Unique loopP.V := (inferInstance : Unique Unit)
  unfold hom
  rw [finsum_eq_sum_of_fintype]
  exact Fintype.sum_equiv (Equiv.funUnique loopP.V G.V) _ _ fun f => mapValue_loopP G f

theorem mapValue_C5 {S : Type} [CommSemiring S] (G : SGraph S) (f : ZMod 5 → G.V) :
    mapValue C5 G f = ∏ j : ZMod 5, G.π (f j) (f (j + 1)) := by
  unfold mapValue
  simp only [C5, Multiset.map_map]
  rfl

theorem prod_five {M : Type} [CommMonoid M] (g : ZMod 5 → M) :
    ∏ j, g j = g 0 * g 1 * g 2 * g 3 * g 4 :=
  Fin.prod_univ_five g

theorem hom_C5 {S : Type} [CommSemiring S] (G : SGraph S) [Fintype G.V] [DecidableEq G.V] :
    hom C5 G = ∑ f : ZMod 5 → G.V, ∏ j : ZMod 5, G.π (f j) (f (j + 1)) := by
  unfold hom
  rw [finsum_eq_sum_of_fintype]
  exact Finset.sum_congr rfl fun f _ => mapValue_C5 G f

/-! ### The Boolean semiring -/

theorem bool_cases (x : Boolean) : x = 0 ∨ x = 1 := by
  cases x with
  | false => exact Or.inl rfl
  | true => exact Or.inr rfl

theorem bool_zero_ne_one : (0 : Boolean) ≠ 1 := by
  show (false : Bool) ≠ true
  decide

theorem bool_add_eq_one (x y : Boolean) : x + y = 1 ↔ x = 1 ∨ y = 1 := by
  rcases bool_cases x with rfl | rfl <;> rcases bool_cases y with rfl | rfl <;>
    simp only [true_or, or_true, or_self, iff_true] <;>
    first | exact bool_zero_ne_one | rfl

theorem bool_mul_eq_one (x y : Boolean) : x * y = 1 ↔ x = 1 ∧ y = 1 := by
  rcases bool_cases x with rfl | rfl <;> simp

theorem bool_sum_eq_one {α : Type} (s : Finset α) (f : α → Boolean) :
    ∑ a ∈ s, f a = 1 ↔ ∃ a ∈ s, f a = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, bool_add_eq_one, ih]; simp

theorem bool_prod_eq_one (m : Multiset Boolean) : m.prod = 1 ↔ ∀ x ∈ m, x = 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => rw [Multiset.prod_cons, bool_mul_eq_one, ih]; simp

theorem bool_hom_eq_one (F : Pattern) (G : SGraph Boolean) :
    hom F G = 1 ↔ ∃ f : F.V → G.V, ∀ e ∈ F.edges, G.weight (Sym2.map f e) = 1 := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite G.V
  unfold hom
  rw [finsum_eq_sum_of_fintype, bool_sum_eq_one]
  simp only [Finset.mem_univ, true_and, mapValue, bool_prod_eq_one, Multiset.mem_map]
  constructor
  · rintro ⟨f, hf⟩; exact ⟨f, fun e he => hf _ ⟨e, he, rfl⟩⟩
  · rintro ⟨f, hf⟩; exact ⟨f, fun x ⟨e, he, hx⟩ => hx ▸ hf e he⟩

/-! ### The Boolean class `𝒢_{C₅}` -/

/-- No vertex carries a loop. -/
def LoopFree (G : SGraph Boolean) : Prop := ∀ v, G.π v v ≠ 1

/-- No triangle: three pairwise adjacent vertices are not pairwise distinct. -/
def TriangleFree (G : SGraph Boolean) : Prop :=
  ∀ u v w, G.π u v = 1 → G.π v w = 1 → G.π w u = 1 → u = v ∨ v = w ∨ w = u

/-- `G` contains a 5-cycle: five distinct vertices `c 0, …, c 4`, cyclically adjacent. -/
def HasC5 (G : SGraph Boolean) : Prop :=
  ∃ c : ZMod 5 → G.V, Function.Injective c ∧ ∀ j, G.π (c j) (c (j + 1)) = 1

/-- `𝒢_{C₅}`: loop-free, triangle-free Boolean graphs containing a 5-cycle. -/
def GC5 : Set (SGraph Boolean) := {G | LoopFree G ∧ TriangleFree G ∧ HasC5 G}

theorem ne_of_adj {G : SGraph Boolean} (hG : LoopFree G) {u v : G.V} (h : G.π u v = 1) :
    u ≠ v := by
  rintro rfl; exact hG u h

/-- A closed walk of length 5 in a loop-free, triangle-free graph is a 5-cycle: a
5-cycle can only be mapped to a loop, a triangle or a 5-cycle. -/
theorem injective_of_closed_walk {G : SGraph Boolean} (hL : LoopFree G) (hT : TriangleFree G)
    (c : ZMod 5 → G.V) (hc : ∀ j, G.π (c j) (c (j + 1)) = 1) : Function.Injective c := by
  have e41 : ∀ j : ZMod 5, j + 4 + 1 = j := by decide
  have e23 : ∀ j : ZMod 5, j + 2 + 1 = j + 3 := by decide
  have e34 : ∀ j : ZMod 5, j + 3 + 1 = j + 4 := by decide
  have e32 : ∀ j : ZMod 5, j + 3 + 2 = j := by decide
  -- two vertices at distance `2` on the walk give a triangle (or a loop)
  have two : ∀ j, c j ≠ c (j + 2) := by
    intro j hj
    have h1 := hc (j + 2)
    have h2 := hc (j + 3)
    have h3 := hc (j + 4)
    rw [e23] at h1
    rw [e34] at h2
    rw [e41, hj] at h3
    rcases hT _ _ _ h1 h2 h3 with h | h | h
    · exact ne_of_adj hL h1 h
    · exact ne_of_adj hL h2 h
    · exact ne_of_adj hL h3 h
  intro j k hjk
  by_contra hne
  have hd : k = j + (k - j) := by ring
  have hcases : ∀ d : ZMod 5, d ≠ 0 → d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 := by decide
  rcases hcases (k - j) (sub_ne_zero.mpr (Ne.symm hne)) with h | h | h | h <;>
    rw [h] at hd <;> subst hd
  · exact ne_of_adj hL (hc j) hjk
  · exact two j hjk
  · exact two (j + 3) (by rw [e32]; exact hjk.symm)
  · exact ne_of_adj hL (hc (j + 4)) (by rw [e41]; exact hjk.symm)

/-- A homomorphism of Boolean graphs. -/
def BMap (G H : SGraph Boolean) : Prop :=
  ∃ φ : G.V → H.V, ∀ u v, G.π u v = 1 → H.π (φ u) (φ v) = 1

open Classical in
/-- The pattern graph underlying a Boolean graph: its `1`-edges. -/
noncomputable def canon (G : SGraph Boolean) : Pattern where
  V := G.V
  edges := Multiset.filter (fun e => G.weight e = 1)
    (@Finset.univ (Sym2 G.V) (Fintype.ofFinite _)).val

/-- Boolean homomorphism indistinguishability is homomorphic equivalence. -/
theorem bmap_of_homEquiv {G H : SGraph Boolean} (hGH : HomEquiv Boolean G H) : BMap G H := by
  classical
  have hmem : ∀ e : Sym2 G.V, e ∈ (canon G).edges ↔ G.weight e = 1 := fun e => by
    change e ∈ Multiset.filter (fun e => G.weight e = 1) _ ↔ _
    rw [Multiset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨@Finset.mem_univ _ (Fintype.ofFinite _) _, h⟩⟩
  have hG : hom (canon G) G = 1 :=
    (bool_hom_eq_one _ _).mpr ⟨fun x => x, fun e he => by
      induction e using Sym2.ind with
      | h a b => exact (hmem s(a, b)).1 he⟩
  obtain ⟨φ, hφ⟩ := (bool_hom_eq_one _ _).mp ((hGH (canon G) trivial) ▸ hG)
  exact ⟨φ, fun u v huv => hφ s(u, v) ((hmem _).2 huv)⟩

/-- `𝒢_{C₅}` is closed under homomorphic equivalence. -/
theorem GC5_closed (G H : SGraph Boolean) (hG : G ∈ GC5) (hGH : HomEquiv Boolean G H) :
    H ∈ GC5 := by
  obtain ⟨hL, hT, c, -, hc⟩ := hG
  obtain ⟨φ, hφ⟩ := bmap_of_homEquiv (fun F _ => (hGH F trivial).symm)
  obtain ⟨ψ, hψ⟩ := bmap_of_homEquiv hGH
  -- `H` maps to `G`: a loop in `H` would give a loop in `G`
  have hL' : LoopFree H := fun v hv => hL _ (hφ v v hv)
  -- a triangle can only be mapped to a loop or a triangle
  have hT' : TriangleFree H := by
    intro u v w huv hvw hwu
    rcases hT _ _ _ (hφ _ _ huv) (hφ _ _ hvw) (hφ _ _ hwu) with h | h | h
    · exact absurd (h ▸ hφ _ _ huv) (hL _)
    · exact absurd (h ▸ hφ _ _ hvw) (hL _)
    · exact absurd (h ▸ hφ _ _ hwu) (hL _)
  -- `G` maps to `H`: the 5-cycle of `G` goes to a closed walk of length 5 in `H`
  exact ⟨hL', hT', ψ ∘ c, injective_of_closed_walk hL' hT' _ fun j => hψ _ _ (hc j),
    fun j => hψ _ _ (hc j)⟩

/-! ### Facts about `ℕ[Y]` -/

/-- `ℕ[Y]`, the polynomials with natural coefficients in the variables `Y_i`, `i ∈ ℕ`. -/
abbrev NY := MvPolynomial ℕ ℕ

theorem coeff_le_sum {ι : Type} (s : Finset ι) (f : ι → NY) (m : ℕ →₀ ℕ) {j : ι} (hj : j ∈ s) :
    coeff m (f j) ≤ coeff m (∑ i ∈ s, f i) := by
  rw [coeff_sum]
  exact Finset.single_le_sum (f := fun i => coeff m (f i)) (fun _ _ => Nat.zero_le _) hj

theorem coeff_mul_ge (p q : NY) (a b : ℕ →₀ ℕ) :
    coeff a p * coeff b q ≤ coeff (a + b) (p * q) := by
  classical
  rw [coeff_mul]
  have hmem : (a, b) ∈ Finset.antidiagonal (a + b) := Finset.mem_antidiagonal.mpr rfl
  exact Finset.single_le_sum (f := fun x : (ℕ →₀ ℕ) × (ℕ →₀ ℕ) => coeff x.1 p * coeff x.2 q)
    (fun _ _ => Nat.zero_le _) hmem

/-- A product of `5` distinct variables `Y_{a 0} ⋯ Y_{a 4}` (as exponent vector; the five
variables are indexed by the vertices `ℤ/5` of `C₅`). -/
def IsC5Mono (m : ℕ →₀ ℕ) : Prop :=
  ∃ a : ZMod 5 → ℕ, Function.Injective a ∧ m = ∑ j, Finsupp.single (a j) 1

theorem mono_apply_le_one {a : ZMod 5 → ℕ} (ha : Function.Injective a) (i : ℕ) :
    (∑ j, Finsupp.single (a j) 1 : ℕ →₀ ℕ) i ≤ 1 := by
  classical
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_boole, Nat.cast_id]
  refine Finset.card_le_one.mpr fun j hj k hk => ha ?_
  rw [(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2]

theorem mono_ne_zero (a : ZMod 5 → ℕ) : (∑ j, Finsupp.single (a j) 1 : ℕ →₀ ℕ) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun m : ℕ →₀ ℕ => m (a 0)) h0
  simp only [Finsupp.coe_zero, Pi.zero_apply] at h1
  rw [Finsupp.finsetSum_apply] at h1
  have := Finset.single_le_sum (f := fun j => (Finsupp.single (a j) 1 : ℕ →₀ ℕ) (a 0))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ 0)
  simp only [Finsupp.single_eq_same] at this
  omega

/-! ### The query algorithm `((loop, C₅), {0} × P)` -/

/-- `P`: the non-zero polynomials each of whose monomials is a product of exactly `5`
different variables, with a coefficient divisible by `10`. -/
def P : Set NY := {p | p ≠ 0 ∧ ∀ m ∈ p.support, IsC5Mono m ∧ 10 ∣ coeff m p}

/-- The patterns `(F₁, C₅)`, `F₁` a single vertex with a loop. -/
def pats : Fin 2 → Pattern := ![loopP, C5]

/-- The algorithm `(𝓕, X)` with `X = {0} × P`. -/
noncomputable def alg : QueryAlgorithm NY where
  k := 2
  pos := Nat.two_pos
  F := pats
  connected := fun i => by fin_cases i; exacts [loopP_connected, C5_connected]
  X := {t | t 0 = 0 ∧ t 1 ∈ P}

theorem mem_class_iff (G : SGraph NY) :
    G ∈ alg.Class ↔ hom loopP G = 0 ∧ hom C5 G ∈ P := Iff.rfl

/-! ### The automorphisms of `C₅`

The dihedral group `D₅` (of order `10 = |Aut(C₅)|`) acts on `V(C₅) = ℤ/5` by
`r i : x ↦ x + i` and `sr i : x ↦ -x - i`. -/

/-- The action of `D₅` on `ℤ/5`. -/
def act : DihedralGroup 5 → ZMod 5 → ZMod 5
  | .r i, x => x + i
  | .sr i, x => -x - i

theorem act_mul : ∀ (g k : DihedralGroup 5) (x : ZMod 5), act (g * k) x = act g (act k x) := by
  decide

theorem act_one : ∀ x : ZMod 5, act 1 x = x := by decide

instance dihAction : MulAction (DihedralGroup 5) (ZMod 5) where
  smul := act
  one_smul := act_one
  mul_smul := act_mul

/-- Only the identity of `D₅` fixes every vertex of `C₅`. -/
theorem act_faithful : ∀ g : DihedralGroup 5, (∀ x : ZMod 5, g • x = x) → g = 1 := by decide

/-- Every element of `D₅` is an automorphism of `C₅`: it maps the edge `{j, j + 1}` to
`{σ j, σ j + 1}` or to `{σ j, σ j - 1}`. -/
theorem act_succ : ∀ g : DihedralGroup 5,
    (∀ j : ZMod 5, g • (j + 1) = g • j + 1) ∨ (∀ j : ZMod 5, g • (j + 1) = g • j - 1) := by
  decide

attribute [local instance] arrowAction

/-- Precomposing a map `C₅ → G` with an automorphism of `C₅` does not change its value. -/
theorem prod_smul {S : Type} [CommSemiring S] (G : SGraph S) (g : DihedralGroup 5)
    (f : ZMod 5 → G.V) :
    ∏ j : ZMod 5, G.π ((g • f) j) ((g • f) (j + 1)) = ∏ j : ZMod 5, G.π (f j) (f (j + 1)) := by
  have hb : Function.Bijective (fun x : ZMod 5 => g⁻¹ • x) := MulAction.bijective g⁻¹
  change ∏ j : ZMod 5, G.π (f (g⁻¹ • j)) (f (g⁻¹ • (j + 1))) = _
  rcases act_succ g⁻¹ with hs | hs
  · exact Fintype.prod_bijective _ hb _ _ fun j => by rw [hs]
  · refine Fintype.prod_bijective (fun j => g⁻¹ • j - 1)
      ((Equiv.subRight (1 : ZMod 5)).bijective.comp hb) _ _ fun j => ?_
    rw [hs, G.symm, sub_add_cancel]

/-! ### The claim, first part: accepted graphs are mapped into `𝒢_{C₅}` -/

variable (h : MvPolynomial ℕ ℕ →+* Boolean) (hker : ∀ p, h p = 0 → p = 0)
include hker

theorem h_eq_one_iff (p : NY) : h p = 1 ↔ p ≠ 0 := by
  refine ⟨fun h1 h0 => ?_, fun hp => (bool_cases (h p)).resolve_left fun h0 => hp (hker _ h0)⟩
  rw [h0, map_zero] at h1
  exact bool_zero_ne_one h1

omit hker in
theorem loops_zero (G : SGraph NY) (hG : hom loopP G = 0) (v : G.V) : G.π v v = 0 := by
  classical
  let _ := Fintype.ofFinite G.V
  rw [hom_loopP] at hG
  ext m
  have := coeff_le_sum Finset.univ (fun v => G.π v v) m (Finset.mem_univ v)
  rw [hG, coeff_zero] at this
  rw [coeff_zero]
  omega

omit hker in
/-- Folding `C₅` onto a closed walk `u, v, w` of length `3` (the edge `uv` is
traversed three times) produces the monomial `3 m_{uv} + m_{vw} + m_{wu}` in
`hom(C₅, G)`. -/
theorem fold_mem_support (G : SGraph NY) (u v w : G.V) (mu mv mw : ℕ →₀ ℕ)
    (hu : coeff mu (G.π u v) ≠ 0) (hv : coeff mv (G.π v w) ≠ 0)
    (hw : coeff mw (G.π w u) ≠ 0) :
    mu + mv + mw + mu + mu ∈ (hom C5 G).support := by
  classical
  let _ := Fintype.ofFinite G.V
  rw [mem_support_iff, hom_C5]
  let f : ZMod 5 → G.V := ![u, v, w, u, v]
  refine Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le ?_ (coeff_le_sum _ _ _ (Finset.mem_univ f)))
  rw [show (∏ j : ZMod 5, G.π (f j) (f (j + 1)))
      = G.π u v * G.π v w * G.π w u * G.π u v * G.π u v from by
    rw [prod_five]
    obtain ⟨e1, e2, e3, e4, e5⟩ : ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧
        ((2 : ZMod 5) + 1 = 3) ∧ ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide
    obtain ⟨f0, f1, f2, f3, f4⟩ : f 0 = u ∧ f 1 = v ∧ f 2 = w ∧ f 3 = u ∧ f 4 = v :=
      ⟨rfl, rfl, rfl, rfl, rfl⟩
    rw [e1, e2, e3, e4, e5, f0, f1, f2, f3, f4, G.symm v u]]
  refine lt_of_lt_of_le ?_ (coeff_mul_ge _ _ _ _)
  refine Nat.mul_pos (lt_of_lt_of_le ?_ (coeff_mul_ge _ _ _ _)) (Nat.pos_of_ne_zero hu)
  refine Nat.mul_pos (lt_of_lt_of_le ?_ (coeff_mul_ge _ _ _ _)) (Nat.pos_of_ne_zero hu)
  refine Nat.mul_pos (lt_of_lt_of_le ?_ (coeff_mul_ge _ _ _ _)) (Nat.pos_of_ne_zero hw)
  exact Nat.mul_pos (Nat.pos_of_ne_zero hu) (Nat.pos_of_ne_zero hv)

omit hker in
/-- If `hom(C₅, G) ∈ P`, the tripled edge of a fold has only constant monomials. -/
theorem tripled_zero (G : SGraph NY) (hP : hom C5 G ∈ P) (u v w : G.V) (mu mv mw : ℕ →₀ ℕ)
    (hu : coeff mu (G.π u v) ≠ 0) (hv : coeff mv (G.π v w) ≠ 0)
    (hw : coeff mw (G.π w u) ≠ 0) : mu = 0 := by
  obtain ⟨a, ha, hm⟩ := (hP.2 _ (fold_mem_support G u v w mu mv mw hu hv hw)).1
  ext i
  have h1 := mono_apply_le_one ha i
  rw [← hm] at h1
  simp only [Finsupp.add_apply] at h1
  simp only [Finsupp.coe_zero, Pi.zero_apply]
  omega

/-- **Claim, first part.** If `hom(𝓕, G) ∈ X`, then `h(G) ∈ 𝒢_{C₅}`. -/
theorem map_mem_GC5 (G : SGraph NY) (hG : G ∈ alg.Class) : G.map h ∈ GC5 := by
  rw [mem_class_iff] at hG
  obtain ⟨hloop, hP⟩ := hG
  have hadj : ∀ u v, (G.map h).π u v = 1 ↔ G.π u v ≠ 0 := fun u v => h_eq_one_iff h hker _
  -- loops are ruled out by the first component
  have hL : LoopFree (G.map h) := fun v hv => (hadj v v).mp hv (loops_zero G hloop v)
  -- a triangle (indeed any closed walk of length 3) is ruled out by folding `C₅` onto
  -- it; the fold is rotated so that each of the three edges in turn is the tripled one
  have hT : TriangleFree (G.map h) := by
    intro u v w huv hvw hwu
    exfalso
    obtain ⟨mu, hmu⟩ := ne_zero_iff.mp ((hadj u v).mp huv)
    obtain ⟨mv, hmv⟩ := ne_zero_iff.mp ((hadj v w).mp hvw)
    obtain ⟨mw, hmw⟩ := ne_zero_iff.mp ((hadj w u).mp hwu)
    have h1 := tripled_zero G hP u v w mu mv mw hmu hmv hmw
    have h2 := tripled_zero G hP v w u mv mw mu hmv hmw hmu
    have h3 := tripled_zero G hP w u v mw mu mv hmw hmu hmv
    -- all three edges carry constants: the folded monomial has degree `0`
    obtain ⟨a, -, hm⟩ := (hP.2 _ (fold_mem_support G u v w mu mv mw hmu hmv hmw)).1
    rw [h1, h2, h3] at hm
    exact mono_ne_zero a (by rw [← hm]; simp)
  -- `hom(C₅, G) ≠ 0`, so some map `C₅ → G` has non-zero value: a 5-cycle
  refine ⟨hL, hT, ?_⟩
  classical
  let _ := Fintype.ofFinite G.V
  have hne := hP.1
  rw [hom_C5] at hne
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hc : ∀ j, (G.map h).π (f j) (f (j + 1)) = 1 := fun j =>
    (hadj _ _).mpr fun h0 => hf (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  exact ⟨f, injective_of_closed_walk hL hT f hc, hc⟩


/-! ### The claim, second part: lifts with distinct variables -/

omit hker in
/-- In a graph whose edges carry distinct variables and whose image `h(G)` is loop-free and
triangle-free, a map `C₅ → G` of non-zero value is injective, and its value is the product
of the five distinct variables on the edges of its image. -/
theorem prod_shape (G : SGraph NY) (e : Sym2 G.V → ℕ) (he : Function.Injective e)
    (hform : ∀ u v, G.π u v ≠ 0 → G.π u v = X (e s(u, v)))
    (hL : LoopFree (G.map h)) (hT : TriangleFree (G.map h))
    (hadj : ∀ u v, (G.map h).π u v = 1 ↔ G.π u v ≠ 0)
    (f : ZMod 5 → G.V) (hf : ∀ j, G.π (f j) (f (j + 1)) ≠ 0) :
    Function.Injective (fun j : ZMod 5 => e s(f j, f (j + 1))) ∧
      ∏ j : ZMod 5, G.π (f j) (f (j + 1))
        = monomial (∑ j : ZMod 5, Finsupp.single (e s(f j, f (j + 1))) 1) 1 := by
  have hinj : Function.Injective f :=
    injective_of_closed_walk hL hT f fun j => (hadj _ _).mpr (hf j)
  refine ⟨fun j k hjk => ?_, ?_⟩
  · have hjk' : (j : ZMod 5) = k → j = k := id
    rcases Sym2.eq_iff.mp (he hjk) with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact hinj h1
    · have := hinj h1
      have := hinj h2
      have hc : ∀ j k : ZMod 5, j = k + 1 → j + 1 = k → False := by decide
      exact (hc j k (by assumption) (by assumption)).elim
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun j _ => hform _ _ (hf j)

omit hker in
theorem coeff_prod_le_one (G : SGraph NY) (e : Sym2 G.V → ℕ) (he : Function.Injective e)
    (hform : ∀ u v, G.π u v ≠ 0 → G.π u v = X (e s(u, v)))
    (hL : LoopFree (G.map h)) (hT : TriangleFree (G.map h))
    (hadj : ∀ u v, (G.map h).π u v = 1 ↔ G.π u v ≠ 0) (m : ℕ →₀ ℕ)
    (f : ZMod 5 → G.V) : coeff m (∏ j : ZMod 5, G.π (f j) (f (j + 1))) ≤ 1 := by
  classical
  by_cases hf : ∀ j, G.π (f j) (f (j + 1)) ≠ 0
  · rw [(prod_shape h G e he hform hL hT hadj f hf).2, coeff_monomial]
    split_ifs <;> omega
  · push Not at hf
    obtain ⟨j, hj⟩ := hf
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, coeff_zero]
    omega

omit hker in
/-- The coefficients of `hom(C₅, G)` are multiples of `|Aut(C₅)| = 10`: `D₅` acts freely on
the maps `C₅ → G` contributing to a given monomial, so by Burnside's lemma their number is
`10` times the number of orbits. -/
theorem ten_dvd_coeff (G : SGraph NY) (e : Sym2 G.V → ℕ) (he : Function.Injective e)
    (hform : ∀ u v, G.π u v ≠ 0 → G.π u v = X (e s(u, v)))
    (hL : LoopFree (G.map h)) (hT : TriangleFree (G.map h))
    (hadj : ∀ u v, (G.map h).π u v = 1 ↔ G.π u v ≠ 0) (m : ℕ →₀ ℕ) :
    10 ∣ coeff m (hom C5 G) := by
  classical
  let _ := Fintype.ofFinite G.V
  -- the maps contributing to `m`, a set closed under the action of `D₅`
  let B : SubMulAction (DihedralGroup 5) (ZMod 5 → G.V) :=
    { carrier := {f | coeff m (∏ j : ZMod 5, G.π (f j) (f (j + 1))) ≠ 0}
      smul_mem' := fun g f hf => by
        change coeff m (∏ j : ZMod 5, G.π ((g • f) j) ((g • f) (j + 1))) ≠ 0
        rwa [prod_smul] }
  have hcount : coeff m (hom C5 G) = Fintype.card B := by
    rw [hom_C5, coeff_sum, Fintype.card_subtype, Finset.card_filter]
    refine Finset.sum_congr rfl fun f _ => ?_
    have := coeff_prod_le_one h G e he hform hL hT hadj m f
    by_cases hc : f ∈ B
    · rw [if_pos hc]
      have hc' : coeff m (∏ j : ZMod 5, G.π (f j) (f (j + 1))) ≠ 0 := hc
      omega
    · rw [if_neg hc]
      have hc' : ¬ coeff m (∏ j : ZMod 5, G.π (f j) (f (j + 1))) ≠ 0 := hc
      omega
  -- the action is free: a map of non-zero value is injective
  have hfree : ∀ g : DihedralGroup 5, g ≠ 1 → IsEmpty (MulAction.fixedBy B g) := by
    intro g hg
    constructor
    rintro ⟨f, hfix⟩
    apply hg
    have hf : ∀ j, G.π (f.1 j) (f.1 (j + 1)) ≠ 0 := fun j h0 =>
      f.2 (by rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, coeff_zero])
    have hinj := injective_of_closed_walk hL hT f.1 fun j => (hadj _ _).mpr (hf j)
    have hfix' : g • f.1 = f.1 := congrArg Subtype.val (MulAction.mem_fixedBy.mp hfix)
    have : g⁻¹ = 1 := act_faithful _ fun x => hinj (congrFun hfix' x)
    rw [← inv_inj, this, inv_one]
  have hsum : ∑ g : DihedralGroup 5, Fintype.card (MulAction.fixedBy B g) = Fintype.card B := by
    rw [Finset.sum_eq_single (1 : DihedralGroup 5)]
    · exact Fintype.card_congr
        (Equiv.subtypeUnivEquiv fun x => MulAction.mem_fixedBy.mpr (one_smul _ x))
    · intro g _ hg
      have := hfree g hg
      exact Fintype.card_eq_zero
    · intro h1; exact absurd (Finset.mem_univ _) h1
  rw [hcount, ← hsum, MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group,
    DihedralGroup.card]
  exact Dvd.intro_left _ rfl

/-- **Claim, second part.** If every edge of `G` carries its own variable and
`h(G) ∈ 𝒢_{C₅}`, then `hom(𝓕, G) ∈ X`. -/
theorem mem_class_of_distinct (G : SGraph NY) (e : Sym2 G.V → ℕ) (he : Function.Injective e)
    (hform : ∀ u v, G.π u v ≠ 0 → G.π u v = X (e s(u, v))) (hG : G.map h ∈ GC5) :
    G ∈ alg.Class := by
  classical
  let _ := Fintype.ofFinite G.V
  obtain ⟨hL, hT, c, -, hc⟩ := hG
  let c' : ZMod 5 → G.V := c
  have hadj : ∀ u v, (G.map h).π u v = 1 ↔ G.π u v ≠ 0 := fun u v => h_eq_one_iff h hker _
  refine (mem_class_iff G).mpr
    ⟨?_, ?_, fun m hm => ⟨?_, ten_dvd_coeff h G e he hform hL hT hadj m⟩⟩
  · -- `G` is loop-free
    rw [hom_loopP]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_contra hv
    exact hL v ((hadj v v).mpr hv)
  · -- the 5-cycle of `h(G)` contributes a monomial
    have hcne : ∀ j, G.π (c' j) (c' (j + 1)) ≠ 0 := fun j => (hadj _ _).mp (hc j)
    have h1 := coeff_le_sum Finset.univ (fun f : ZMod 5 → G.V => ∏ j, G.π (f j) (f (j + 1)))
      (∑ j : ZMod 5, Finsupp.single (e s(c' j, c' (j + 1))) 1) (Finset.mem_univ c')
    rw [← hom_C5, (prod_shape h G e he hform hL hT hadj c' hcne).2, coeff_monomial,
      if_pos rfl] at h1
    intro h0
    rw [h0, coeff_zero] at h1
    omega
  · -- every monomial comes from an injective map, i.e. from a 5-cycle with distinct variables
    rw [mem_support_iff, hom_C5, coeff_sum] at hm
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hf' : ∀ j, G.π (f j) (f (j + 1)) ≠ 0 := fun j h0 =>
      hf (by rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, coeff_zero])
    obtain ⟨ha, hprod⟩ := prod_shape h G e he hform hL hT hadj f hf'
    rw [hprod, coeff_monomial] at hf
    refine ⟨_, ha, ?_⟩
    by_contra hne
    exact hf (if_neg (Ne.symm hne))

/-! ### `h(𝒞) = 𝒢_{C₅}` -/

open Classical in
/-- The lift of a Boolean graph: the edge `{u, v}` carries its own variable `Y_{e{u, v}}`. -/
noncomputable def lift (G' : SGraph Boolean) (e : Sym2 G'.V → ℕ) : SGraph NY where
  V := G'.V
  π u v := if G'.π u v = 1 then X (e s(u, v)) else 0
  symm u v := by rw [G'.symm u v, Sym2.eq_swap]

theorem lift_map (G' : SGraph Boolean) (e : Sym2 G'.V → ℕ) : (lift G' e).map h = G' := by
  obtain ⟨V, π, symm⟩ := G'
  simp only [SGraph.map, lift]
  congr 1
  funext u v
  split_ifs with huv
  · rw [huv]; exact (h_eq_one_iff h hker _).mpr (X_ne_zero _)
  · rw [map_zero]
    exact ((bool_cases (π u v)).resolve_right huv).symm

/-- From the claim: `h(𝒞) = 𝒢_{C₅}`. -/
theorem image_eq : image h alg.Class = GC5 := by
  ext G'
  refine ⟨fun ⟨G, hG, hGG'⟩ => hGG' ▸ map_mem_GC5 h hker G hG, fun hG' => ?_⟩
  classical
  obtain ⟨e, he⟩ := Countable.exists_injective_nat (Sym2 G'.V)
  refine ⟨lift G' e, mem_class_of_distinct h hker _ e he (fun u v huv => ?_) ?_,
    lift_map h hker G' e⟩
  · change (if G'.π u v = 1 then X (e s(u, v)) else 0) ≠ 0 at huv
    change (if G'.π u v = 1 then X (e s(u, v)) else 0) = X (e s(u, v))
    split_ifs at huv ⊢ with h1
    · rfl
    · exact absurd rfl huv
  · rw [lift_map h hker G' e]; exact hG'

omit hker

/-! ### Reducedness: disjoint unions of copies of `C₅` -/

section Union

open Classical in
/-- The disjoint union of a finite family of `S`-graphs: no edges between
different components. -/
noncomputable def DU {S : Type} [CommSemiring S] {ι : Type} [Finite ι] [Nonempty ι]
    (C : ι → SGraph S) : SGraph S where
  V := Σ a, (C a).V
  nonempty := ⟨⟨Classical.arbitrary ι, Classical.arbitrary _⟩⟩
  π p q := if h : p.1 = q.1 then (C q.1).π (h ▸ p.2) q.2 else 0
  symm := by
    rintro ⟨a, x⟩ ⟨b, y⟩
    by_cases hab : a = b
    · subst hab
      simp [(C a).symm x y]
    · rw [dif_neg hab, dif_neg (Ne.symm hab)]

variable {S : Type} [CommSemiring S] {ι : Type} [Finite ι] [Nonempty ι]

theorem DU_π_same (C : ι → SGraph S) (a : ι) (x y : (C a).V) :
    (DU C).π ⟨a, x⟩ ⟨a, y⟩ = (C a).π x y := dif_pos rfl

theorem DU_π_ne (C : ι → SGraph S) {p q : (DU C).V} (h : p.1 ≠ q.1) :
    (DU C).π p q = 0 := dif_neg h

theorem DU_mapValue (F : Pattern) (C : ι → SGraph S) (a : ι) (f : F.V → (C a).V) :
    mapValue F (DU C) (fun x => (⟨a, f x⟩ : (DU C).V)) = mapValue F (C a) f := by
  unfold mapValue
  congr 1
  refine Multiset.map_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | h x y => exact DU_π_same C a (f x) (f y)

theorem DU_mapValue_eq_zero (F : Pattern) (C : ι → SGraph S) (f : F.V → (DU C).V)
    (u v : F.V) (huv : F.underlying.Adj u v) (hne : (f u).1 ≠ (f v).1) :
    mapValue F (DU C) f = 0 := by
  unfold mapValue
  apply Multiset.prod_eq_zero
  rw [Multiset.mem_map]
  have hmem : s(u, v) ∈ F.edges := by
    have := (SimpleGraph.fromRel_adj _ u v).1 huv
    rcases this.2 with h | h
    · exact h
    · rwa [Sym2.eq_swap] at h
  exact ⟨s(u, v), hmem, DU_π_ne C hne⟩

theorem fst_const_of_connected (F : Pattern) (hF : F.Connected) (C : ι → SGraph S)
    (f : F.V → (DU C).V) (hf : ∀ u v, F.underlying.Adj u v → (f u).1 = (f v).1)
    (u v : F.V) : (f u).1 = (f v).1 := by
  obtain ⟨w⟩ := hF.preconnected u v
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- Homomorphism counts of a connected pattern into a disjoint union are sums over the
components. -/
theorem hom_DU (F : Pattern) (hF : F.Connected) (C : ι → SGraph S) [Fintype ι] :
    hom F (DU C) = ∑ a, hom F (C a) := by
  classical
  have : ∀ a, Fintype (C a).V := fun a => Fintype.ofFinite _
  have : Fintype F.V := Fintype.ofFinite _
  have : Fintype (DU C).V := Fintype.ofFinite _
  unfold hom
  rw [finsum_eq_sum_of_fintype]
  simp_rw [finsum_eq_sum_of_fintype]
  rw [← Fintype.sum_sigma (fun p : (Σ a, F.V → (C a).V) => mapValue F (C p.1) p.2)]
  let e : (Σ a, F.V → (C a).V) → (F.V → (DU C).V) := fun p x => ⟨p.1, p.2 x⟩
  refine (Fintype.sum_of_injective e ?_ (fun p => mapValue F (C p.1) p.2)
    (fun f => mapValue F (DU C) f) ?_ ?_).symm
  · rintro ⟨a, f⟩ ⟨b, g⟩ hfg
    obtain ⟨x₀⟩ := (inferInstance : Nonempty F.V)
    have hab : a = b := congrArg Sigma.fst (congrFun hfg x₀)
    subst hab
    have : f = g := funext fun x => by
      have := congrFun hfg x
      exact eq_of_heq (Sigma.mk.inj this).2
    rw [this]
  · intro f hf
    by_contra hne
    apply hf
    have hconst : ∀ u v, F.underlying.Adj u v → (f u).1 = (f v).1 := by
      intro u v huv
      by_contra h
      exact hne (DU_mapValue_eq_zero F C f u v huv h)
    obtain ⟨x₀⟩ := (inferInstance : Nonempty F.V)
    have hx : ∀ x, (f x).1 = (f x₀).1 :=
      fun x => fst_const_of_connected F hF C f hconst x x₀
    refine ⟨⟨(f x₀).1, fun x => cast (congrArg (fun a => (C a).V) (hx x)) (f x).2⟩,
      funext fun x => ?_⟩
    simp only [e]
    refine Sigma.ext (hx x).symm ?_
    exact cast_heq _ _
  · rintro ⟨a, f⟩
    exact (DU_mapValue F C a f).symm

end Union

/-- A copy of `C₅` whose edge `{x, x + 1}` carries the variable `Y_{a x}`. -/
noncomputable def copy (a : ZMod 5 → ℕ) : SGraph NY where
  V := ZMod 5
  π x y := if y = x + 1 then X (a x) else if x = y + 1 then X (a y) else 0
  symm x y := by
    by_cases h1 : y = x + 1
    · have h2 : ¬ x = y + 1 := by subst h1; revert x; decide
      rw [if_pos h1, if_neg h2, if_pos h1]
    · by_cases h2 : x = y + 1
      · rw [if_neg h1, if_pos h2, if_pos h2]
      · rw [if_neg h1, if_neg h2, if_neg h2, if_neg h1]

instance (a : ZMod 5 → ℕ) : Fintype (copy a).V := inferInstanceAs (Fintype (ZMod 5))

instance (a : ZMod 5 → ℕ) : DecidableEq (copy a).V := inferInstanceAs (DecidableEq (ZMod 5))

theorem copy_adj (a : ZMod 5 → ℕ) (x y : ZMod 5) (hxy : (copy a).π x y ≠ 0) :
    y = x + 1 ∨ x = y + 1 := by
  change (if y = x + 1 then X (a x) else if x = y + 1 then X (a y) else 0) ≠ 0 at hxy
  split_ifs at hxy with h1 h2
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd rfl hxy

theorem hom_loopP_copy (a : ZMod 5 → ℕ) : hom loopP (copy a) = 0 := by
  rw [hom_loopP]
  refine Finset.sum_eq_zero fun (y : ZMod 5) _ => ?_
  change (if y = y + 1 then X (a y) else if y = y + 1 then X (a y) else 0) = 0
  rw [if_neg (ne_add_one y), if_neg (ne_add_one y)]

/-- The ten automorphisms of `C₅`, as maps `ℤ/5 → ℤ/5`. -/
def rho : ZMod 5 × Bool → ZMod 5 → ZMod 5
  | (i, false), x => i + x
  | (i, true), x => i - x

theorem rho_injective : Function.Injective rho := by
  have key : ∀ d d' : ZMod 5 × Bool, rho d 0 = rho d' 0 → rho d 1 = rho d' 1 → d = d' := by
    decide
  exact fun d d' hdd' => key d d' (congrFun hdd' 0) (congrFun hdd' 1)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- A closed walk of length `5` in the 5-cycle `ℤ/5` goes once around it. -/
theorem cyc5 : ∀ a0 a1 : ZMod 5, (a1 = a0 + 1 ∨ a0 = a1 + 1) →
    ∀ a2 : ZMod 5, (a2 = a1 + 1 ∨ a1 = a2 + 1) →
    ∀ a3 : ZMod 5, (a3 = a2 + 1 ∨ a2 = a3 + 1) →
    ∀ a4 : ZMod 5, (a4 = a3 + 1 ∨ a3 = a4 + 1) → (a0 = a4 + 1 ∨ a4 = a0 + 1) →
    (a1 = a0 + 1 ∧ a2 = a0 + 2 ∧ a3 = a0 + 3 ∧ a4 = a0 + 4) ∨
    (a1 = a0 - 1 ∧ a2 = a0 - 2 ∧ a3 = a0 - 3 ∧ a4 = a0 - 4) := by
  decide

/-- The maps `C₅ → copy a` of non-zero value are exactly the ten automorphisms. -/
theorem mem_range_rho (a : ZMod 5 → ℕ) (f : ZMod 5 → ZMod 5)
    (hf : ∏ j : ZMod 5, (copy a).π (f j) (f (j + 1)) ≠ 0) : f ∈ Set.range rho := by
  have hadj : ∀ j, f (j + 1) = f j + 1 ∨ f j = f (j + 1) + 1 := fun j =>
    copy_adj a _ _ fun h0 => hf (Finset.prod_eq_zero (Finset.mem_univ j) h0)
  obtain ⟨e1, e2, e3, e4, e5⟩ : ((0 : ZMod 5) + 1 = 1) ∧ ((1 : ZMod 5) + 1 = 2) ∧
      ((2 : ZMod 5) + 1 = 3) ∧ ((3 : ZMod 5) + 1 = 4) ∧ ((4 : ZMod 5) + 1 = 0) := by decide
  have h0 := hadj 0
  have h1 := hadj 1
  have h2 := hadj 2
  have h3 := hadj 3
  have h4 := hadj 4
  rw [e1] at h0; rw [e2] at h1; rw [e3] at h2; rw [e4] at h3; rw [e5] at h4
  have hx : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
  rcases cyc5 _ _ h0 _ h1 _ h2 _ h3 h4 with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3, g4⟩
  · refine ⟨(f 0, false), funext fun x => ?_⟩
    rcases hx x with rfl | rfl | rfl | rfl | rfl
    · exact add_zero _
    · exact g1.symm
    · exact g2.symm
    · exact g3.symm
    · exact g4.symm
  · refine ⟨(f 0, true), funext fun x => ?_⟩
    rcases hx x with rfl | rfl | rfl | rfl | rfl
    · exact sub_zero _
    · exact g1.symm
    · exact g2.symm
    · exact g3.symm
    · exact g4.symm

theorem prod_X_eq (a : ZMod 5 → ℕ) :
    ∏ x : ZMod 5, (X (a x) : NY) = monomial (∑ j, Finsupp.single (a j) 1) 1 := by
  rw [monomial_sum_one]
  rfl

/-- `hom(C₅, copy a) = 10 · Y_{a 0} ⋯ Y_{a 4}`: one term for each automorphism of `C₅`. -/
theorem hom_copy (a : ZMod 5 → ℕ) :
    hom C5 (copy a) = monomial (∑ j, Finsupp.single (a j) 1) 10 := by
  classical
  have hterm : ∀ d, ∏ j : ZMod 5, (copy a).π (rho d j) (rho d (j + 1))
      = monomial (∑ j, Finsupp.single (a j) 1) 1 := by
    rintro ⟨i, b⟩
    rw [← prod_X_eq]
    cases b with
    | false =>
      refine Fintype.prod_bijective (fun j => i + j) (Equiv.addLeft i).bijective _ _
        fun j => ?_
      change (if i + (j + 1) = i + j + 1 then X (a (i + j)) else _) = _
      rw [if_pos (add_assoc i j 1).symm]
    | true =>
      refine Fintype.prod_bijective (fun j => i - (j + 1))
        ((Equiv.subLeft i).bijective.comp (Equiv.addRight 1).bijective) _ _ fun j => ?_
      have hne : ¬ i - (j + 1) = i - j + 1 := by revert i j; decide
      change (if i - (j + 1) = i - j + 1 then X (a (i - j)) else
        if i - j = i - (j + 1) + 1 then X (a (i - (j + 1))) else 0) = _
      rw [if_neg hne, if_pos (by ring)]
  rw [hom_C5, ← Fintype.sum_of_injective (κ := ZMod 5 → (copy a).V) rho rho_injective
    (fun d => ∏ j : ZMod 5, (copy a).π (rho d j) (rho d (j + 1)))
    (fun f => ∏ j : ZMod 5, (copy a).π (f j) (f (j + 1)))
    (fun f hf => by_contra fun h0 => hf (mem_range_rho a f h0)) fun d => rfl]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ,
    show Fintype.card (ZMod 5 × Bool) = 10 from rfl, smul_monomial]
  rfl

/-- **Reducedness.** Every `p ∈ P` is `hom(C₅, G)` for a disjoint union `G` of copies of
`C₅`: `coeff_m(p) / 10` copies annotated with the five variables of `m`, for each
monomial `m` of `p`. -/
theorem realise (p : NY) (hP : p ∈ P) : ∃ G : SGraph NY, hom loopP G = 0 ∧ hom C5 G = p := by
  classical
  choose a ha hm using fun m : p.support => (hP.2 m.1 m.2).1
  have hne : Nonempty ((m : p.support) × Fin (coeff m.1 p / 10)) := by
    obtain ⟨m, hc⟩ := ne_zero_iff.mp hP.1
    have hm' := mem_support_iff.mpr hc
    have h10 := (hP.2 m hm').2
    exact ⟨⟨⟨m, hm'⟩, ⟨0, Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hc) h10) (by norm_num)⟩⟩⟩
  let C : ((m : p.support) × Fin (coeff m.1 p / 10)) → SGraph NY := fun x => copy (a x.1)
  refine ⟨DU C, ?_, ?_⟩
  · -- no loops
    rw [hom_DU loopP loopP_connected C]
    exact Finset.sum_eq_zero fun x _ => hom_loopP_copy _
  · -- the 5-cycle count
    rw [hom_DU C5 C5_connected C, Fintype.sum_sigma]
    simp only [C, hom_copy, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    conv_rhs => rw [← support_sum_monomial_coeff p, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hm m, smul_monomial, smul_eq_mul, Nat.div_mul_cancel (hP.2 m.1 m.2).2]

theorem alg_reduced : alg.Reduced := by
  rintro t ⟨ht0, hP⟩
  obtain ⟨G, h0, h1⟩ := realise _ hP
  have key : ∀ i : Fin 2, hom (pats i) G = t i := by
    intro i
    fin_cases i
    · exact h0.trans ht0.symm
    · exact h1
  exact ⟨G, funext key⟩

/-! ### The Boolean triangle -/

/-- The Boolean triangle. -/
noncomputable def triangle : SGraph Boolean where
  V := Fin 3
  π u v := if u = v then 0 else 1
  symm u v := by
    by_cases huv : u = v
    · subst huv; rfl
    · rw [if_neg huv, if_neg (Ne.symm huv)]

theorem triangle_not_mem : triangle ∉ GC5 := by
  rintro ⟨-, hT, -⟩
  have adj : ∀ u v : Fin 3, u ≠ v → triangle.π u v = 1 := fun u v huv => if_neg huv
  rcases hT (0 : Fin 3) (1 : Fin 3) (2 : Fin 3) (adj 0 1 (by decide)) (adj 1 2 (by decide))
    (adj 2 0 (by decide)) with h | h | h <;>
    exact absurd (congrArg Fin.val h) (by simp)

theorem hom_loopP_triangle : hom loopP triangle = 0 := by
  rw [@hom_loopP _ _ triangle (inferInstance : Fintype (Fin 3))]
  exact Finset.sum_eq_zero fun v _ => if_pos rfl

/-- `C₅` folds onto the triangle. -/
theorem hom_C5_triangle : hom C5 triangle = 1 := by
  let f : ZMod 5 → Fin 3 := ![0, 1, 2, 0, 1]
  refine (bool_hom_eq_one _ _).mpr ⟨f, fun e he => ?_⟩
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.mp
    (show e ∈ Multiset.map (fun j : ZMod 5 => s(j, j + 1)) Finset.univ.val from he)
  have hne : ∀ j : ZMod 5, f j ≠ f (j + 1) := by
    intro j
    have hx : ∀ x : ZMod 5, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by decide
    rcases hx j with rfl | rfl | rfl | rfl | rfl <;> decide
  exact if_neg (hne j)

/-- An element of `P`: `10 · Y₀Y₁Y₂Y₃Y₄`. -/
theorem P_nonempty : (monomial (∑ j : ZMod 5, Finsupp.single j.val 1) 10 : NY) ∈ P := by
  classical
  refine ⟨(monomial_eq_zero.not).mpr (by norm_num), fun m hm => ?_⟩
  rw [support_monomial, if_neg (by norm_num), Finset.mem_singleton] at hm
  subst hm
  exact ⟨⟨_, ZMod.val_injective 5, rfl⟩, by rw [coeff_monomial, if_pos rfl]⟩

/--
---
conclusion: Lax190964.WeakClosureCounterexample.exists_not_preserved
---
Paper's proof: with `𝓕 = (loop, C₅)` and `X = {0} × P`, the claim gives `h(𝒞) = 𝒢_{C₅}`,
the class of loop-free, triangle-free Boolean graphs containing a 5-cycle, which is closed
under homomorphic equivalence `≡^𝔹`; the algorithm is reduced via disjoint copies of `C₅`;
and `(𝓕, h(X))` with `h(X) = {(0, 1)}` accepts the triangle, which is not in `h(𝒞)`.
-/
theorem exists_not_preserved (h : MvPolynomial ℕ ℕ →+* Boolean)
    (hker : ∀ p, h p = 0 → p = 0) :
    ∃ (C : Set (SGraph (MvPolynomial ℕ ℕ))) (A : QueryAlgorithm (MvPolynomial ℕ ℕ)),
      WeakClosure h C ∧ A.Reduced ∧ A.Recognises C ∧ ¬ A.Preserves h := by
  refine ⟨alg.Class, alg, ?_, alg_reduced, fun _ => Iff.rfl, fun hP => ?_⟩
  · -- weak closure: `h(𝒞) = 𝒢_{C₅}` is closed under `≡^𝔹`
    intro G' H' hG' hGH
    rw [image_eq h hker] at hG' ⊢
    exact GC5_closed G' H' hG' hGH
  · -- `(𝓕, h(X))` accepts the triangle, as `h(X) = {(0, 1)}`, but the triangle is not
    -- in `h(𝒞) = 𝒢_{C₅}`
    apply triangle_not_mem
    rw [← image_eq h hker]
    refine (hP triangle).mpr ⟨![0, monomial (∑ j : ZMod 5, Finsupp.single j.val 1) 10],
      ⟨rfl, P_nonempty⟩, funext fun i => ?_⟩
    fin_cases i
    · change h 0 = hom loopP triangle
      rw [map_zero, hom_loopP_triangle]
    · change h (monomial _ 10) = hom C5 triangle
      rw [hom_C5_triangle, h_eq_one_iff h hker]
      exact (monomial_eq_zero.not).mpr (by norm_num)

end Lax190964Proofs.WeakClosureCounterexample
