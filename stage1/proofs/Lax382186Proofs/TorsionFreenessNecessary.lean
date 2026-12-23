import Lax382186.TorsionFreenessNecessary
import Lax382186.ConnectedPatterns
import Lax382186.LowWidthForests
import Lax382186.HomCountsCommute
import Lax382186.PowerPropagation
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.LinearCombination

namespace Lax382186Proofs.TorsionFreenessNecessary

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

section Regular

variable {R : Type} [CommSemiring R]

/-- The sum over all maps `V → V(G)` of the product of edge weights of `E`. -/
noncomputable def homSum (G : SGraph R) [Fintype G.V] (V : Type) [Fintype V] [DecidableEq V]
    (E : Multiset (Sym2 V)) : R :=
  ∑ f : V → G.V, (E.map fun e => G.weight (Sym2.map f e)).prod

/-- Base case: if all edges are loops (e.g. a single vertex), the count is a multiple of
`|V(G)|`. -/
theorem homSum_single (G : SGraph R) [Fintype G.V] (Lv : R) (hL : ∀ u, G.π u u = Lv)
    (V : Type) [Fintype V] [DecidableEq V] (E : Multiset (Sym2 V))
    (hV : Fintype.card V = 1) :
    ∃ r, homSum G V E = Fintype.card G.V • r := by
  have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV.le
  refine ⟨Lv ^ Multiset.card E, ?_⟩
  have : ∀ f : V → G.V, (E.map fun e => G.weight (Sym2.map f e)).prod = Lv ^ Multiset.card E := by
    intro f
    rw [Multiset.map_congr rfl (g := fun _ => Lv), Multiset.map_const', Multiset.prod_replicate]
    intro e _
    induction e using Sym2.ind with
    | _ a b =>
      rw [Subsingleton.elim b a]
      simp [SGraph.weight, hL]
  unfold homSum
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fun, hV, pow_one]

/-- Leaf removal: for a tree pattern on `V`, the count is a multiple of `|V(G)|`, provided
all loops of `G` carry the same weight and the weighted power-degree sums of `G` do not
depend on the vertex. -/
theorem homSum_tree (G : SGraph R) [Fintype G.V] (Lv : R) (hL : ∀ u, G.π u u = Lv)
    (c : ℕ → R) (hc : ∀ w m, ∑ u, G.π w u ^ m = c m) :
    ∀ (k : ℕ) (V : Type) [Fintype V] [DecidableEq V] (E : Multiset (Sym2 V)),
      Fintype.card V = k + 1 → (SimpleGraph.fromRel fun u v : V => s(u, v) ∈ E).IsTree →
      ∃ r, homSum G V E = Fintype.card G.V • r := by
  intro k
  induction k with
  | zero =>
    intro V _ _ E hV _
    exact homSum_single G Lv hL V E hV
  | succ k ih =>
    intro V _ _ E hV htree
    classical
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    set T := SimpleGraph.fromRel fun u v : V => s(u, v) ∈ E with hTdef
    obtain ⟨ℓ, hdeg⟩ := htree.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hadj, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hpℓ : p ≠ ℓ := (T.ne_of_adj hadj).symm
    let ρ : V → {j // j ≠ ℓ} := fun a => if h : a = ℓ then ⟨p, hpℓ⟩ else ⟨a, h⟩
    have hρ : ∀ a (h : a ≠ ℓ), ρ a = ⟨a, h⟩ := fun a h => by simp [ρ, h]
    let E' : Multiset (Sym2 {j // j ≠ ℓ}) := (E.filter (fun e => ℓ ∉ e)).map (Sym2.map ρ)
    have hmemE' : ∀ u v : {j // j ≠ ℓ}, s(u, v) ∈ E' ↔ s(u.1, v.1) ∈ E := by
      intro u v
      simp only [E', Multiset.mem_map, Multiset.mem_filter]
      constructor
      · rintro ⟨e, ⟨he, hℓ⟩, hev⟩
        have : Sym2.map Subtype.val (Sym2.map ρ e) = e := by
          rw [Sym2.map_map]
          refine (Sym2.map_congr (g := id) fun x hx => ?_).trans (by simp)
          have hx' : x ≠ ℓ := fun h => hℓ (h ▸ hx)
          simp [hρ x hx']
        rw [hev] at this
        simpa [← this] using he
      · intro h
        refine ⟨s(u.1, v.1), ⟨h, ?_⟩, ?_⟩
        · simp only [Sym2.mem_iff, not_or]
          exact ⟨fun h' => u.2 h'.symm, fun h' => v.2 h'.symm⟩
        · simp [hρ u.1 u.2, hρ v.1 v.2]
    have hadj' : ∀ u v : {j // j ≠ ℓ},
        (SimpleGraph.fromRel fun u v : {j // j ≠ ℓ} => s(u, v) ∈ E').Adj u v ↔ T.Adj u.1 v.1 := by
      intro u v
      simp only [hTdef, SimpleGraph.fromRel_adj, hmemE', ne_eq, Subtype.ext_iff]
    have htree' : (SimpleGraph.fromRel fun u v : {j // j ≠ ℓ} => s(u, v) ∈ E').IsTree := by
      refine ⟨?_, ?_⟩
      · have hc := htree.connected.induce_compl_singleton_of_degree_eq_one hdeg
        let φ : T.induce ({ℓ}ᶜ : Set V) →g
            (SimpleGraph.fromRel fun u v : {j // j ≠ ℓ} => s(u, v) ∈ E') :=
          { toFun := fun x => ⟨x.1, x.2⟩
            map_rel' := fun {x y} h => (hadj' _ _).mpr h }
        exact hc.map φ (fun y => ⟨⟨y.1, y.2⟩, rfl⟩)
      · let φ : (SimpleGraph.fromRel fun u v : {j // j ≠ ℓ} => s(u, v) ∈ E') →g T :=
          { toFun := Subtype.val
            map_rel' := fun {x y} h => (hadj' x y).mp h }
        exact htree.isAcyclic.comap φ Subtype.val_injective
    have hcardW : Fintype.card {j // j ≠ ℓ} = k + 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨r, hr⟩ := ih {j // j ≠ ℓ} E' hcardW htree'
    set Eℓ := E.filter (fun e => ℓ ∈ e) with hEℓ
    set a := Multiset.card (Eℓ.filter Sym2.IsDiag)
    set b := Multiset.card (Eℓ.filter fun e => ¬ e.IsDiag)
    -- the edges at the leaf: `a` loops and `b` parallel edges to `p`
    have hleaf : ∀ f : V → G.V,
        (Eℓ.map fun e => G.weight (Sym2.map f e)).prod = Lv ^ a * G.π (f ℓ) (f p) ^ b := by
      intro f
      rw [← Multiset.filter_add_not Sym2.IsDiag Eℓ, Multiset.map_add, Multiset.prod_add]
      congr 1
      · rw [Multiset.map_congr rfl (g := fun _ => Lv), Multiset.map_const',
          Multiset.prod_replicate]
        intro e he
        rw [hEℓ, Multiset.mem_filter, Multiset.mem_filter] at he
        obtain ⟨⟨-, hℓe⟩, hd⟩ := he
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.mk_isDiag_iff] at hd
          subst hd
          simp [SGraph.weight, hL]
      · rw [Multiset.map_congr rfl (g := fun _ => G.π (f ℓ) (f p)), Multiset.map_const',
          Multiset.prod_replicate]
        intro e he
        rw [hEℓ, Multiset.mem_filter, Multiset.mem_filter] at he
        obtain ⟨⟨heE, hℓe⟩, hd⟩ := he
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.mk_isDiag_iff] at hd
          rw [Sym2.mem_iff] at hℓe
          rcases hℓe with rfl | rfl
          · have : y = p := huniq y ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨hd, Or.inl heE⟩)
            subst this
            simp [SGraph.weight]
          · have : x = p := huniq x ((SimpleGraph.fromRel_adj _ _ _).mpr ⟨Ne.symm hd, Or.inr heE⟩)
            subst this
            simp [SGraph.weight, G.symm]
    have hrest : ∀ (u : G.V) (g : {j // j ≠ ℓ} → G.V),
        ((E.filter fun e => ℓ ∉ e).map fun e =>
            G.weight (Sym2.map ((Equiv.funSplitAt ℓ G.V).symm (u, g)) e)).prod =
          (E'.map fun e => G.weight (Sym2.map g e)).prod := by
      intro u g
      simp only [E', Multiset.map_map]
      congr 1
      refine Multiset.map_congr rfl fun e he => ?_
      rw [Multiset.mem_filter] at he
      simp only [Function.comp_apply, Sym2.map_map]
      congr 1
      refine Sym2.map_congr fun x hx => ?_
      have hx' : x ≠ ℓ := fun h => he.2 (h ▸ hx)
      simp [Equiv.funSplitAt_symm_apply, hx', hρ x hx']
    have hdecomp : homSum G V E = homSum G {j // j ≠ ℓ} E' * (Lv ^ a * c b) := by
      unfold homSum
      rw [← (Equiv.funSplitAt ℓ G.V).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      have hsplit : ∀ f : V → G.V, (E.map fun e => G.weight (Sym2.map f e)).prod =
          (Eℓ.map fun e => G.weight (Sym2.map f e)).prod *
            ((E.filter fun e => ℓ ∉ e).map fun e => G.weight (Sym2.map f e)).prod := by
        intro f
        rw [← Multiset.prod_add, ← Multiset.map_add, hEℓ, Multiset.filter_add_not]
      simp only [hsplit, hleaf, hrest]
      have hp' : ∀ u, (Equiv.funSplitAt ℓ G.V).symm (u, g) p = g ⟨p, hpℓ⟩ := by
        intro u
        simp [Equiv.funSplitAt_symm_apply, hpℓ]
      have hℓ' : ∀ u, (Equiv.funSplitAt ℓ G.V).symm (u, g) ℓ = u := by
        intro u
        simp [Equiv.funSplitAt_symm_apply]
      simp only [hp', hℓ']
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm]
      congr 2
      rw [← hc (g ⟨p, hpℓ⟩) b]
      exact Finset.sum_congr rfl fun u _ => by rw [G.symm]
    exact ⟨r * (Lv ^ a * c b), by rw [hdecomp, hr, smul_mul_assoc]⟩

end Regular

section Construction

open Polynomial

/-- The edge valuation of the counterexample graph over `ℕ[X]` for `n = k + 2`: a centre
`none` joined to everything, and `n + 1` cliques `{i} × Fin (n - 1)`; all loops carry `X`
and all other edges `1`. -/
noncomputable def piG (k : ℕ) :
    Option (Fin (k + 3) × Fin (k + 1)) → Option (Fin (k + 3) × Fin (k + 1)) → ℕ[X]
  | none, none => X
  | none, some _ => 1
  | some _, none => 1
  | some (i, j), some (i', j') => if i = i' then (if j = j' then X else 1) else 0

theorem piG_symm (k : ℕ) (u v : Option (Fin (k + 3) × Fin (k + 1))) : piG k u v = piG k v u := by
  rcases u with _ | ⟨i, j⟩ <;> rcases v with _ | ⟨i', j'⟩ <;> simp only [piG]
  simp only [eq_comm]

/-- The counterexample `ℕ[X]`-graph `G` (paper, proof of Theorem 4.8). -/
noncomputable def Gx (k : ℕ) : SGraph ℕ[X] where
  V := Option (Fin (k + 3) × Fin (k + 1))
  π := piG k
  symm := piG_symm k

/-- Reduction of coefficients modulo `n = k + 2`. -/
noncomputable abbrev φ (k : ℕ) : ℕ[X] →+* (ZMod (k + 2))[X] :=
  Polynomial.mapRingHom (Nat.castRingHom (ZMod (k + 2)))

noncomputable instance (k : ℕ) : Fintype ((Gx k).map (φ k)).V :=
  inferInstanceAs (Fintype (Option (Fin (k + 3) × Fin (k + 1))))

theorem natCast_self_zero (k : ℕ) : ((k + 2 : ℕ) : (ZMod (k + 2))[X]) = 0 := by
  rw [← map_natCast Polynomial.C, ZMod.natCast_self, map_zero]

/-- The power-degree sums of `G` modulo `n` do not depend on the vertex. -/
theorem regular (k : ℕ) (w : ((Gx k).map (φ k)).V) (m : ℕ) :
    ∑ u, ((Gx k).map (φ k)).π w u ^ m =
      ∑ u, ((Gx k).map (φ k)).π (none : Option (Fin (k + 3) × Fin (k + 1))) u ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm' : m ≠ 0 := hm.ne'
  change ∑ u : Option (Fin (k + 3) × Fin (k + 1)), (φ k (piG k w u)) ^ m =
    ∑ u : Option (Fin (k + 3) × Fin (k + 1)), (φ k (piG k none u)) ^ m
  rcases w with _ | ⟨i, j⟩
  · rfl
  simp only [Fintype.sum_option, Fintype.sum_prod_type, piG, apply_ite (φ k), ite_pow, map_one,
    map_zero, one_pow, zero_pow hm', Finset.sum_const, Finset.card_univ]
  have hX : (φ k) X = X := by simp
  rw [hX]
  have hirr : ∀ x : Fin (k + 3), (∑ x_1 : Fin (k + 1),
      if i = x then (if j = x_1 then (X : (ZMod (k + 2))[X]) ^ m else 1) else 0) =
      if i = x then ∑ x_1 : Fin (k + 1), (if j = x_1 then (X : (ZMod (k + 2))[X]) ^ m else 1)
      else 0 := by
    intro x
    split_ifs <;> simp
  simp only [hirr, Finset.sum_ite_eq, Finset.mem_univ, if_true, Fintype.card_prod,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hsum : ∑ j' : Fin (k + 1), (if j = j' then (X : (ZMod (k + 2))[X]) ^ m else 1) =
      ((k + 1 : ℕ) : (ZMod (k + 2))[X]) + ((X : (ZMod (k + 2))[X]) ^ m - 1) := by
    rw [Finset.sum_congr rfl (g := fun j' => 1 + if j = j' then (X : (ZMod (k + 2))[X]) ^ m - 1
      else 0) (fun j' _ => by split_ifs <;> ring), Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  rw [hsum]
  have h0 := natCast_self_zero k
  push_cast at h0 ⊢
  linear_combination (-(↑k + 1) : (ZMod (k + 2))[X]) * h0

theorem card_zero (k : ℕ) :
    ((Fintype.card ((Gx k).map (φ k)).V : ℕ) : (ZMod (k + 2))[X]) = 0 := by
  change ((Fintype.card (Option (Fin (k + 3) × Fin (k + 1))) : ℕ) : (ZMod (k + 2))[X]) = 0
  have h0 := natCast_self_zero k
  simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]
  push_cast at h0 ⊢
  linear_combination (↑k + 2 : (ZMod (k + 2))[X]) * h0

/-- Claim of the paper: hom counts from trees into `G` vanish modulo `n`. -/
theorem hom_map_φ_eq_zero (k : ℕ) (F : Pattern) (hc : F.Connected)
    (ha : F.underlying.IsAcyclic) : hom F ((Gx k).map (φ k)) = 0 := by
  classical
  let _ : Fintype F.V := Fintype.ofFinite F.V
  have hL : ∀ u, ((Gx k).map (φ k)).π u u = X := by
    intro u
    change φ k (piG k u u) = X
    rcases u with _ | ⟨i, j⟩ <;> simp [piG]
  obtain ⟨r, hr⟩ := homSum_tree ((Gx k).map (φ k)) X hL
    (fun m => ∑ u, ((Gx k).map (φ k)).π (none : Option (Fin (k + 3) × Fin (k + 1))) u ^ m)
    (fun w m => regular k w m) (Fintype.card F.V - 1) F.V F.edges
    (by have := Fintype.card_pos (α := F.V); omega) ⟨hc, ha⟩
  have hh : hom F ((Gx k).map (φ k)) = homSum ((Gx k).map (φ k)) F.V F.edges := by
    unfold hom homSum mapValue
    rw [finsum_eq_sum_of_fintype]
  rw [hh, hr, nsmul_eq_mul, card_zero, zero_mul]

/-- Hence every coefficient of a tree hom count into `G` is divisible by `n`. -/
theorem dvd_coeff (k : ℕ) (F : Pattern) (hc : F.Connected) (ha : F.underlying.IsAcyclic)
    (i : ℕ) : (k + 2) ∣ (hom F (Gx k)).coeff i := by
  have h := hom_map_φ_eq_zero k F hc ha
  rw [Lax382186.HomCountsCommute.hom_map] at h
  have := congrArg (fun P => Polynomial.coeff P i) h
  simp only [φ, Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
    eq_natCast, ZMod.natCast_eq_zero_iff] at this
  exact this

/-- A polynomial over `ℕ` all of whose coefficients are divisible by `n` takes the same value
at `s` and `t` whenever `n * s = n * t` (via Lemma 3.4). -/
theorem eval₂_eq {S : Type} [CommSemiring S] (n : ℕ) (s t : S) (hst : n • s = n • t)
    (P : ℕ[X]) (hP : ∀ i, n ∣ P.coeff i) :
    P.eval₂ (Nat.castRingHom S) s = P.eval₂ (Nat.castRingHom S) t := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨d, hd⟩ := hP i
  have key := Lax382186.PowerPropagation.nsmul_pow_eq s t n i hst
  rw [hd, eq_natCast, Nat.cast_mul, nsmul_eq_mul, nsmul_eq_mul] at *
  calc (n : S) * d * s ^ i = d * (n * s ^ i) := by ring
    _ = d * (n * t ^ i) := by rw [key]
    _ = (n : S) * d * t ^ i := by ring

/-- The sentence `∃ x₀ ∀ x₁ E x₀ x₁`. -/
def sentence : Lax382186.FirstOrderLogic.Formula :=
  .ex 0 (.all 1 (.rel 0 1))

theorem sentence_isSentence : sentence.IsSentence := by
  unfold Lax382186.FirstOrderLogic.Formula.IsSentence
  decide

theorem sentence_vars : sentence.vars.card ≤ 2 := by
  decide

theorem sentence_qr : sentence.qr ≤ 2 := by
  decide

/-- In `G_s`, the sentence `∃ x₀ ∀ x₁ E x₀ x₁` has value `s`. -/
theorem sentence_value {S : Type} [CommSemiring S] (k : ℕ) (s : S) :
    sentence.value ((Gx k).map (Polynomial.eval₂RingHom (Nat.castRingHom S) s)) = s := by
  classical
  simp only [Lax382186.FirstOrderLogic.Formula.value, sentence,
    Lax382186.FirstOrderLogic.Formula.eval, Function.update_self]
  simp only [Function.update_of_ne (show (0 : ℕ) ≠ 1 by decide), Function.update_self]
  change ∑ᶠ v : Option (Fin (k + 3) × Fin (k + 1)), ∏ᶠ w : Option (Fin (k + 3) × Fin (k + 1)),
    Polynomial.eval₂RingHom (Nat.castRingHom S) s (piG k v w) = s
  simp only [finsum_eq_sum_of_fintype, finprod_eq_prod_of_fintype, Fintype.sum_option,
    Fintype.prod_option]
  have hzero : ∀ p : Fin (k + 3) × Fin (k + 1),
      ∏ q : Fin (k + 3) × Fin (k + 1),
        Polynomial.eval₂RingHom (Nat.castRingHom S) s (piG k (some p) (some q)) = 0 := by
    intro p
    obtain ⟨i', hi'⟩ := exists_ne p.1
    refine Finset.prod_eq_zero (i := (i', p.2)) (Finset.mem_univ _) ?_
    simp [piG, hi'.symm]
  simp only [hzero, mul_zero, Finset.sum_const_zero, add_zero]
  simp [piG]

/-- `G_s` and `G_t` have the same hom counts from all trees (with loops and parallel edges). -/
theorem hom_eq_of_tree {S : Type} [CommSemiring S] (k : ℕ) (s t : S)
    (hst : (k + 2) • s = (k + 2) • t) (F : Pattern) (hc : F.Connected)
    (ha : F.underlying.IsAcyclic) :
    hom F ((Gx k).map (Polynomial.eval₂RingHom (Nat.castRingHom S) s)) =
      hom F ((Gx k).map (Polynomial.eval₂RingHom (Nat.castRingHom S) t)) := by
  rw [Lax382186.HomCountsCommute.hom_map, Lax382186.HomCountsCommute.hom_map,
    Polynomial.coe_eval₂RingHom, Polynomial.coe_eval₂RingHom]
  exact eval₂_eq (k + 2) s t hst _ (dvd_coeff k F hc ha)

end Construction

open Lax382186.FirstOrderLogic Lax382186.SemiringProperties in
/--
---
conclusion: Lax382186.TorsionFreenessNecessary.torsionFree
---
Given `n * s = n * t` with `s ≠ t`, the `ℕ[X]`-graph `G` of the paper (a centre joined to
`n + 1` cliques of size `n - 1`, all loops `X`) has tree hom counts with all coefficients
divisible by `n` (leaf-removal induction modulo `n`), so `G_s`, `G_t` agree on all patterns of
treewidth `≤ 1` / treedepth `≤ 2` (Lemmas 2.7, 2.8, Prop. 2.5, Lemma 3.4), while
`∃ x₀ ∀ x₁ E x₀ x₁` takes the values `s ≠ t`.
-/
theorem torsionFree {S : Type} [CommSemiring S] [Nontrivial S]
    (h : (∀ G H : SGraph S,
          HomEquivTw S 1 G H ↔ LogicallyEquivalent S (fun φ => φ.vars.card ≤ 2) G H) ∨
        (∀ G H : SGraph S,
          HomEquivTd S 2 G H ↔ LogicallyEquivalent S (fun φ => φ.qr ≤ 2) G H)) :
    TorsionFree S := by
  intro n s t hn hst
  by_contra hne
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := by
    rcases n with _ | _ | k
    · omega
    · simp at hst; exact absurd hst hne
    · exact ⟨k, rfl⟩
  set Gs := (Gx k).map (Polynomial.eval₂RingHom (Nat.castRingHom S) s)
  set Gt := (Gx k).map (Polynomial.eval₂RingHom (Nat.castRingHom S) t)
  have hval : sentence.value Gs ≠ sentence.value Gt := by
    rw [sentence_value, sentence_value]; exact hne
  rcases h with h | h
  · have hhom : HomEquivTw S 1 Gs Gt := by
      by_contra hne'
      obtain ⟨F, hc, htw, hF⟩ := Lax382186.ConnectedPatterns.exists_connected_tw 1 Gs Gt hne'
      exact hF (hom_eq_of_tree k s t hst F hc
        (Lax382186.LowWidthForests.isAcyclic_of_tw_le_one_or_td_le_two F (Or.inl htw)))
    exact hval ((h Gs Gt).mp hhom sentence sentence_isSentence sentence_vars)
  · have hhom : HomEquivTd S 2 Gs Gt := by
      by_contra hne'
      obtain ⟨F, hc, htd, hF⟩ := Lax382186.ConnectedPatterns.exists_connected_td 2 Gs Gt hne'
      exact hF (hom_eq_of_tree k s t hst F hc
        (Lax382186.LowWidthForests.isAcyclic_of_tw_le_one_or_td_le_two F (Or.inr htd)))
    exact hval ((h Gs Gt).mp hhom sentence sentence_isSentence sentence_qr)

end Lax382186Proofs.TorsionFreenessNecessary
