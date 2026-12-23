import Lax190964.StrongSemiringCounterexample
import Lax382186.LovaszTheorem
import Lax382186.EmbeddingCharacterisations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination

/-!
# Proposition 6.17: preservation fails for a non-lattice target semiring

This follows the paper's proof. By Proposition 3.7 and Theorem 5.2, `≡^{ℤ[i]}` is
isomorphism (`homEquiv_iff_iso`; we embed `ℤ[i]` into the characteristic-`0` field `ℂ`
rather than `ℚ[i]`). With `F` the double loop, `X₀ = {0}` and
`X_{k+1} = {hom(F, G) | G ∼ H, H ∈ 𝒞_k}` where `G ∼ H :⟺ h(G) ≅ h(H)` and `𝒞_k` is the class
recognised by `(F, X_k)`, the algorithm is `(F, X)` with `X = ⋃ X_k`.

* `description_of_X` (Claim 6.17.1) and `invariant_for_X` (Claim 6.17.2:
  `p ≡ 2q(x²+1) mod (x²+1)²` for all `p ∈ X`), with the kernel of `h` being the multiples of
  `x² + 1` (`Q_dvd_of_evalI_eq_zero`).
* `alg_strongClosure`: `𝒞` is closed under `∼` by construction.
* `alg_reduced`: `0 ∈ X₀` is the count of a loop-free graph, and the elements of `X_{k+1}`
  are homomorphism counts by definition (the paper leaves this implicit).
* `B_not_mem_image`: the paper's final step. A preimage of `B` has loops `x + k`, `1 + k'`
  with `k, k'` multiples of `x² + 1`, so its count is
  `≡ (x²+1)(1 + 2u) mod (x²+1)²`. The paper's "in either case the remainder is not of the
  form `2q(x²+1)`" is made precise by a parity argument: cancelling `x² + 1` from
  `(x²+1)(1 + 2u) = 2q(x²+1) + (x²+1)² r` and evaluating at `x = 1` (where `x² + 1 = 2`)
  gives an odd number equal to an even one.
-/

namespace Lax190964Proofs.StrongSemiringCounterexample

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms
  Lax190964.StrongSemiringCounterexample Polynomial

/-! ### The pattern: one vertex with a double loop -/

/-- One vertex carrying two loops. -/
def doubleLoop : Pattern where
  V := Unit
  edges := {s((), ()), s((), ())}

theorem doubleLoop_connected : doubleLoop.Connected := by
  refine ⟨fun u v => ?_⟩
  cases u; cases v; exact SimpleGraph.Reachable.refl _

/-- `hom(F, G) = ∑_v π(v, v)²`. -/
theorem hom_doubleLoop {S : Type} [CommSemiring S] (G : SGraph S) [Fintype G.V] :
    hom doubleLoop G = ∑ v : G.V, G.π v v ^ 2 := by
  classical
  let : Fintype doubleLoop.V := (inferInstance : Fintype Unit)
  let : Unique doubleLoop.V := (inferInstance : Unique Unit)
  unfold hom
  rw [finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (Equiv.funUnique doubleLoop.V G.V)
    (fun f => mapValue doubleLoop G f) (fun v => G.π v v ^ 2) fun f => ?_
  simp [mapValue, doubleLoop, SGraph.weight, sq]
  rfl

/-! ### The kernel of evaluation at `i` -/

/-- `x² + 1`. -/
noncomputable def Q : Polynomial ℤ := X ^ 2 + C 1

theorem Q_monic : Q.Monic := monic_X_pow_add_C _ (by norm_num)

theorem Q_natDegree : Q.natDegree = 2 := natDegree_X_pow_add_C

theorem evalI_apply (p : Polynomial ℤ) : evalI p = aeval (Zsqrtd.sqrtd : GaussianInt) p := rfl

theorem evalI_Q : evalI Q = 0 := by
  rw [evalI_apply, Q, map_add, map_pow, aeval_X, aeval_C]
  ext <;> simp [sq]

/-- Every polynomial with root `i` is divisible by `x² + 1`. -/
theorem Q_dvd_of_evalI_eq_zero (t : Polynomial ℤ) (ht : evalI t = 0) : Q ∣ t := by
  have hdeg : (t %ₘ Q).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt t Q_monic (by
      intro h1
      have := congrArg natDegree h1
      rw [Q_natDegree] at this
      simp at this)
    rw [Q_natDegree] at this
    omega
  have hsplit := modByMonic_add_div t Q
  have hr : evalI (t %ₘ Q) = 0 := by
    have := congrArg evalI hsplit
    rw [map_add, map_mul, evalI_Q, zero_mul, add_zero, ht] at this
    exact this
  rw [← modByMonic_eq_zero_iff_dvd Q_monic]
  rw [eq_X_add_C_of_natDegree_le_one hdeg] at hr ⊢
  set a := (t %ₘ Q).coeff 1
  set b := (t %ₘ Q).coeff 0
  rw [evalI_apply] at hr
  simp only [map_add, map_mul, aeval_X, eq_intCast] at hr
  have hre := congrArg Zsqrtd.re hr
  have him := congrArg Zsqrtd.im hr
  simp at hre him
  simp [hre, him]

theorem exists_of_evalI_eq {s t : Polynomial ℤ} (h : evalI t = evalI s) :
    ∃ k, t = s + Q * k := by
  obtain ⟨k, hk⟩ := Q_dvd_of_evalI_eq_zero (t - s) (by rw [map_sub, h, sub_self])
  exact ⟨k, by rw [← hk]; ring⟩

theorem Q_ne_zero : Q ≠ 0 := Q_monic.ne_zero

/-! ### The invariant -/

/-- `p ≡ 2 q (x² + 1) mod (x² + 1)²` for some `q`. -/
def Inv (p : Polynomial ℤ) : Prop := ∃ q r : Polynomial ℤ, p = 2 * q * Q + Q ^ 2 * r

/-- The inductive step of Claim 6.17.2: if `t_j = (x² + 1) k_j`, then
`∑ (s_j + t_j)² = ∑ s_j² + 2 (∑ s_j k_j)(x² + 1) + (x² + 1)² ∑ k_j²`, so the invariant
passes from `∑ s_j²` to `∑ (s_j + t_j)²`. -/
theorem inv_sum_sq {ι : Type} (s : Finset ι) (a k : ι → Polynomial ℤ)
    (h : Inv (∑ u ∈ s, a u ^ 2)) : Inv (∑ u ∈ s, (a u + Q * k u) ^ 2) := by
  obtain ⟨q, r, hqr⟩ := h
  refine ⟨q + ∑ u ∈ s, a u * k u, r + ∑ u ∈ s, k u ^ 2, ?_⟩
  have : ∑ u ∈ s, (a u + Q * k u) ^ 2
      = ∑ u ∈ s, a u ^ 2 + 2 * (∑ u ∈ s, a u * k u) * Q + Q ^ 2 * ∑ u ∈ s, k u ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  rw [this, hqr]
  ring

/-! ### The inductive definition of `X` -/

/-- `G ∼ H :⟺ h(G) ≅ h(H)`. -/
def Sim (G H : SGraph (Polynomial ℤ)) : Prop := (G.map evalI).Isomorphic (H.map evalI)

/-- The query algorithm `(F, X')` for a set `X' ⊆ ℤ[x]` of accepted values. -/
noncomputable def algOf (X' : Set (Polynomial ℤ)) : QueryAlgorithm (Polynomial ℤ) where
  k := 1
  pos := Nat.one_pos
  F := fun _ => doubleLoop
  connected := fun _ => doubleLoop_connected
  X := {t | t 0 ∈ X'}

theorem mem_algOf_class (X' : Set (Polynomial ℤ)) (G : SGraph (Polynomial ℤ)) :
    G ∈ (algOf X').Class ↔ hom doubleLoop G ∈ X' := Iff.rfl

/-- `X₀ = {0}` and `X_{k+1} = {hom(F, G) | G ∼ H for some H ∈ 𝒞_k}`, where `𝒞_k` is the
class recognised by `(F, X_k)`. -/
def Xs : ℕ → Set (Polynomial ℤ)
  | 0 => {0}
  | k + 1 => {p | ∃ G H : SGraph (Polynomial ℤ),
      Sim G H ∧ H ∈ (algOf (Xs k)).Class ∧ p = hom doubleLoop G}

/-- `X = ⋃_k X_k`. -/
def Xall : Set (Polynomial ℤ) := ⋃ k, Xs k

/-- The algorithm `(F, X)`; `𝒞` is the class it recognises. -/
noncomputable def alg : QueryAlgorithm (Polynomial ℤ) := algOf Xall

/-! ### The two claims -/

/-- **Claim 6.17.1.** Every `p ∈ X_{k+1}` is `∑_j (s_j + t_j)²` with `t_j ∈ ker(h)` and
`∑_j s_j² ∈ X_k`. -/
theorem description_of_X (k : ℕ) (p : Polynomial ℤ) (hp : p ∈ Xs (k + 1)) :
    ∃ (m : ℕ) (s t : Fin m → Polynomial ℤ), (∀ j, evalI (t j) = 0) ∧
      p = ∑ j, (s j + t j) ^ 2 ∧ ∑ j, s j ^ 2 ∈ Xs k := by
  classical
  obtain ⟨G, H, ⟨g, hg⟩, hH, rfl⟩ := hp
  let g0 : G.V ≃ H.V := g
  have hg0 : ∀ y : H.V, evalI (H.π y y) = evalI (G.π (g0.symm y) (g0.symm y)) := fun y => by
    have := hg (g0.symm y) (g0.symm y)
    have hy : g (g0.symm y) = y := g.apply_symm_apply y
    rw [hy] at this
    exact this
  let _ := Fintype.ofFinite G.V
  let _ := Fintype.ofFinite H.V
  -- `s_j` are the loops of `H`, `s_j + t_j` the corresponding loops of `G`
  let e : H.V ≃ Fin (Fintype.card H.V) := Fintype.equivFin H.V
  let s : Fin (Fintype.card H.V) → Polynomial ℤ := fun j => H.π (e.symm j) (e.symm j)
  let t : Fin (Fintype.card H.V) → Polynomial ℤ := fun j =>
    G.π (g0.symm (e.symm j)) (g0.symm (e.symm j)) - s j
  refine ⟨Fintype.card H.V, s, t, fun j => ?_, ?_, ?_⟩
  · simp only [t, s, map_sub]
    rw [hg0, sub_self]
  · rw [hom_doubleLoop]
    refine Fintype.sum_equiv (g0.trans e) _ _ fun v => ?_
    simp [t, s]
  · rw [mem_algOf_class, hom_doubleLoop] at hH
    convert hH using 1
    exact Fintype.sum_equiv e.symm _ _ fun j => rfl

/-- **Claim 6.17.2.** Every `p ∈ X` satisfies `p ≡ 2 q (x² + 1) mod (x² + 1)²`. -/
theorem invariant_for_X : ∀ p ∈ Xall, Inv p := by
  intro p hp
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  induction k generalizing p with
  | zero =>
    rw [show p = 0 from hk]
    exact ⟨0, 0, by ring⟩
  | succ k ih =>
    obtain ⟨m, s, t, ht, rfl, hs⟩ := description_of_X k p hk
    -- `t_j ∈ ker(h)` is a multiple of `x² + 1`
    choose c hc using fun j => Q_dvd_of_evalI_eq_zero (t j) (ht j)
    have := inv_sum_sq Finset.univ s c (ih _ (Set.mem_iUnion.mpr ⟨k, hs⟩) hs)
    simpa only [← hc] using this

/-! ### Reducedness and strong closure -/

/-- A one-vertex graph without loop. -/
noncomputable def G0 : SGraph (Polynomial ℤ) where
  V := Unit
  π _ _ := 0
  symm _ _ := rfl

theorem hom_G0 : hom doubleLoop G0 = 0 := by
  rw [@hom_doubleLoop _ _ G0 (inferInstance : Fintype Unit)]
  simp [G0]

/-! ### Strong closure via Lovász' theorem -/

theorem gaussianInt_embeds : Lax382186.Embeddings.EmbedsIntoCharZeroField GaussianInt :=
  ⟨ℂ, inferInstance, inferInstance, GaussianInt.toComplex, GaussianInt.toComplex_injective⟩

theorem homEquiv_iff_iso (G H : SGraph GaussianInt) : HomEquiv GaussianInt G H ↔ G.Isomorphic H :=
  (Lax382186.LovaszTheorem.homEquiv_iff_isomorphic_iff.mpr
    ((Lax382186.EmbeddingCharacterisations.powerSumProperty_iff GaussianInt).mpr
      gaussianInt_embeds)) G H


/-- `(F, X)` is reduced: `0` is the count of a loop-free graph, and the elements of
`X_{k+1}` are homomorphism counts by definition. -/
theorem alg_reduced : alg.Reduced := by
  rintro t ht
  have ht' : t = fun _ => t (0 : Fin 1) :=
    funext fun i => congrArg t (Subsingleton.elim (α := Fin 1) i 0)
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (show t (0 : Fin 1) ∈ Xall from ht)
  cases k with
  | zero =>
    refine ⟨G0, ?_⟩
    rw [ht', show t (0 : Fin 1) = 0 from hk]
    exact funext fun _ => hom_G0
  | succ k =>
    obtain ⟨G, -, -, -, hG⟩ := hk
    exact ⟨G, by rw [ht', hG]; rfl⟩

/-- `𝒞` is closed under `∼`, hence (by Lovász) satisfies the strong closure condition. -/
theorem alg_strongClosure : StrongClosure evalI alg.Class := by
  intro G H hG hGH
  obtain ⟨g, hg⟩ := (homEquiv_iff_iso _ _).mp hGH
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (show hom doubleLoop G ∈ Xall from hG)
  refine Set.mem_iUnion.mpr ⟨k + 1, H, G, ⟨g.symm, fun u v => ?_⟩, hk, rfl⟩
  rw [← hg (g.symm u) (g.symm v), Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-! ### The Gaussian graph `B` -/

/-- Two vertices with loops `i` and `1`. -/
def B : SGraph GaussianInt where
  V := Fin 2
  π u v := if u = v then (if u = 0 then Zsqrtd.sqrtd else 1) else 0
  symm u v := by
    by_cases h : u = v
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h)]

theorem hom_B : hom doubleLoop B = 0 := by
  rw [@hom_doubleLoop _ _ B (Fin.fintype 2)]
  show (∑ v : Fin 2, B.π v v ^ 2) = 0
  rw [Fin.sum_univ_two]
  ext <;> simp [B, sq]

theorem exists_equiv_of_map_eq {S S' : Type} [CommSemiring S] [CommSemiring S'] (h : S →+* S')
    (G : SGraph S) (G' : SGraph S') (hG' : G.map h = G') :
    ∃ g : G.V ≃ G'.V, ∀ u v, G'.π (g u) (g v) = h (G.π u v) := by
  subst hG'
  exact ⟨Equiv.refl _, fun _ _ => rfl⟩

/-- No preimage of `B` lies in `𝒞`: its loops are `x + k`, `1 + k'` with `k, k'` multiples
of `x² + 1`, and its count violates the invariant of Claim 6.17.2. -/
theorem B_not_mem_image : B ∉ image evalI alg.Class := by
  rintro ⟨A, hA, hAB⟩
  obtain ⟨g, hg⟩ := exists_equiv_of_map_eq evalI A B hAB
  let := Fintype.ofFinite A.V
  have hinv := invariant_for_X (hom doubleLoop A) hA
  rw [hom_doubleLoop] at hinv
  let g' : A.V ≃ Fin 2 := g
  rw [Fintype.sum_equiv g' (fun v => A.π v v ^ 2) (fun w => A.π (g'.symm w) (g'.symm w) ^ 2)
    (fun v => by simp)] at hinv
  rw [Fin.sum_univ_two] at hinv
  have hg' : ∀ w : Fin 2, evalI (A.π (g'.symm w) (g'.symm w)) = B.π w w := fun w => by
    rw [← hg]
    rw [show g (g'.symm w) = w from g.apply_symm_apply w]
  have h0 : evalI (A.π (g'.symm 0) (g'.symm 0)) = evalI X := by
    rw [hg' 0, evalI_apply, aeval_X]; simp [B]
  have h1 : evalI (A.π (g'.symm 1) (g'.symm 1)) = evalI 1 := by
    rw [hg' 1, map_one]; simp [B]
  -- the loops are `x + (x² + 1) a` and `1 + (x² + 1) b`
  obtain ⟨a, ha⟩ := exists_of_evalI_eq h0
  obtain ⟨b, hb⟩ := exists_of_evalI_eq h1
  rw [ha, hb] at hinv
  obtain ⟨q, r, hqr⟩ := hinv
  -- the count is `(x² + 1)(1 + 2(a x + b)) + (x² + 1)²(a² + b²)`; cancel one `x² + 1`
  have hQ : Q = X ^ 2 + 1 := by simp [Q]
  have key : Q * (1 + 2 * (a * X + b) + Q * (a ^ 2 + b ^ 2)) = Q * (2 * q + Q * r) := by
    linear_combination hqr + hQ
  have hcancel := mul_left_cancel₀ Q_ne_zero key
  -- parity at `x = 1`, where `x² + 1 = 2`: odd = even
  have := congrArg (Polynomial.eval 1) hcancel
  simp only [Q, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one, eval_ofNat] at this
  have hodd : (1 : ℤ) = 2 * (q.eval 1 + r.eval 1 - a.eval 1 - b.eval 1 - a.eval 1 ^ 2
      - b.eval 1 ^ 2) := by linear_combination this
  omega

/--
---
conclusion: Lax190964.StrongSemiringCounterexample.exists_not_preserved
---
Paper's proof: `F` the double loop, `X = ⋃ X_k` with `X₀ = {0}` and `X_{k+1}` the counts of
graphs `∼`-related to `𝒞_k`, where `G ∼ H :⟺ h(G) ≅ h(H)` (by Prop 3.7 and Thm 5.2 this is
`h(G) ≡^{ℤ[i]} h(H)`), so `𝒞` is strongly closed. By Claims 6.17.1–6.17.2 every `p ∈ X` is
`≡ 2q(x²+1) mod (x²+1)²`; `h(X) ∋ 0` accepts the graph `B` with loops `i, 1`, none of whose
preimages satisfies this invariant.
-/
theorem exists_not_preserved :
    ∃ (C : Set (SGraph (Polynomial ℤ))) (A : QueryAlgorithm (Polynomial ℤ)),
      A.Reduced ∧ A.Recognises C ∧ StrongClosure evalI C ∧ ¬ A.Preserves evalI := by
  refine ⟨alg.Class, alg, alg_reduced, fun _ => Iff.rfl, alg_strongClosure, fun hP => ?_⟩
  apply B_not_mem_image
  refine (hP B).mpr ⟨fun _ => 0, Set.mem_iUnion.mpr ⟨0, rfl⟩, ?_⟩
  funext i
  change evalI 0 = hom doubleLoop B
  rw [hom_B, map_zero]

end Lax190964Proofs.StrongSemiringCounterexample
