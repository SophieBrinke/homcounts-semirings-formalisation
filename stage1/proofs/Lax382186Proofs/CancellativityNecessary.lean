import Lax382186.CancellativityNecessary
import Lax382186.TorsionFreenessNecessary
import Lax382186.PowerPropagation
import Lax382186.LowWidthForests
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Algebra.BigOperators.Fin

/-!
Proof of Theorem 4.9 (cancellativity is necessary).
-/

namespace Lax382186Proofs.CancellativityNecessary

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.SemiringProperties

variable {S : Type} [CommSemiring S]

/-- The two-vertex `S`-graph on `Bool` with both loops labelled `c` and the
edge between the two vertices labelled `a`. -/
def gr (a c : S) : SGraph S where
  V := Bool
  π x y := if x = y then c else a
  symm x y := by
    by_cases h : x = y
    · simp [h]
    · simp [h, Ne.symm h]

theorem weight_gr (a c : S) (z : Sym2 Bool) :
    (gr a c).weight z = if z.IsDiag then c else a := by
  induction z using Sym2.ind with
  | h x y =>
    simp only [SGraph.weight, Sym2.mk_isDiag_iff]
    rfl

/-- The homomorphism count into `gr`, with the edge label made dependent on
the pattern edge: `∑_f ∏_{d ∈ E(F)} (c if f(d) is a loop, else w d)`. -/
noncomputable def W (F : Pattern) (c : S) (w : Sym2 F.V → S) : S :=
  ∑ᶠ f : F.V → Bool,
    (F.edges.map fun d => if (d.map f).IsDiag then c else w d).prod

theorem hom_gr (F : Pattern) (a c : S) : hom F (gr a c) = W F c (fun _ => a) := by
  unfold hom W mapValue
  congr 1
  funext f
  congr 1
  apply Multiset.map_congr rfl
  intro d _
  exact weight_gr a c _

/-- Changing the label of one pattern edge `e` from `x` to `x'` does not
change `W`, provided `F` is acyclic: the edge is a bridge, and flipping the
colours on its far side swaps the maps that are monochromatic on `e` with
those that are not. -/
theorem W_update (F : Pattern) [DecidableEq (Sym2 F.V)] (hF : F.underlying.IsAcyclic) (c x x' : S)
    (hxx : ∀ m : ℕ, c ^ m + x ^ m = c ^ m + x' ^ m) (w : Sym2 F.V → S)
    (e : Sym2 F.V) :
    W F c (Function.update w e x) = W F c (Function.update w e x') := by
  classical
  have := Fintype.ofFinite F.V
  by_cases he : e ∈ F.edges ∧ ¬ e.IsDiag
  · obtain ⟨hmem, hnd⟩ := he
    induction e using Sym2.ind with
    | h p q =>
    have hpq : p ≠ q := fun h => hnd (Sym2.mk_isDiag_iff.mpr h)
    have hadj : F.underlying.Adj p q := by
      unfold Pattern.underlying
      rw [SimpleGraph.fromRel_adj]
      exact ⟨hpq, Or.inl hmem⟩
    have hnr : ¬ (F.underlying.deleteEdges {s(p, q)}).Reachable p q :=
      SimpleGraph.isBridge_iff.mp (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hF hadj)
    set Gd := F.underlying.deleteEdges {s(p, q)} with hGd
    -- the flip
    let φ : (F.V → Bool) → (F.V → Bool) := fun f v => if Gd.Reachable q v then !f v else f v
    have hφφ : ∀ f, φ (φ f) = f := by
      intro f; funext v; simp only [φ]; split_ifs <;> simp
    let φe : (F.V → Bool) ≃ (F.V → Bool) := ⟨φ, φ, hφφ, hφφ⟩
    have hdiag : ∀ f d, d ∈ F.edges → d ≠ s(p, q) →
        ((d.map (φ f)).IsDiag ↔ (d.map f).IsDiag) := by
      intro f d hd hne
      induction d using Sym2.ind with
      | h i j =>
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff]
      by_cases hij : i = j
      · subst hij; simp
      · have hadj' : Gd.Adj i j := by
          rw [hGd, SimpleGraph.deleteEdges_adj]
          refine ⟨?_, by simpa using hne⟩
          unfold Pattern.underlying
          rw [SimpleGraph.fromRel_adj]
          exact ⟨hij, Or.inl hd⟩
        have hr : Gd.Reachable q i ↔ Gd.Reachable q j :=
          ⟨fun h => h.trans hadj'.reachable, fun h => h.trans hadj'.symm.reachable⟩
        simp only [φ, hr]
        split_ifs <;> cases f i <;> cases f j <;> simp
    have hD : ∀ f, ((s(p, q).map (φ f)).IsDiag ↔ ¬ (s(p, q).map f).IsDiag) := by
      intro f
      simp only [Sym2.map_mk, Sym2.mk_isDiag_iff, φ]
      have h1 : ¬ Gd.Reachable q p := fun h => hnr h.symm
      have h2 : Gd.Reachable q q := SimpleGraph.Reachable.refl q
      rw [if_neg h1, if_pos h2]
      cases f p <;> cases f q <;> simp
    set e := s(p, q) with he_def
    set m := F.edges.count e
    let D : (F.V → Bool) → Prop := fun f => (e.map f).IsDiag
    let R : (F.V → Bool) → S := fun f =>
      ((F.edges.filter (· ≠ e)).map fun d => if (d.map f).IsDiag then c else w d).prod
    have hR : ∀ f, R (φ f) = R f := by
      intro f
      simp only [R]
      congr 1
      apply Multiset.map_congr rfl
      intro d hd
      rw [Multiset.mem_filter] at hd
      simp only [hdiag f d hd.1 hd.2]
    have hsplit : ∀ g : Sym2 F.V → S,
        (F.edges.map g).prod = ((F.edges.filter (· ≠ e)).map g).prod * g e ^ m := by
      intro g
      conv_lhs => rw [← Multiset.filter_add_not (· ≠ e) F.edges]
      rw [Multiset.map_add, Multiset.prod_add]
      congr 1
      have : F.edges.filter (fun d => ¬ d ≠ e) = F.edges.filter (· = e) :=
        Multiset.filter_congr (fun d _ => not_not)
      rw [this, Multiset.filter_eq', Multiset.map_replicate, Multiset.prod_replicate]
    have key : ∀ y : S, W F c (Function.update w e y) =
        (∑ f, if D f then R f else 0) * c ^ m + (∑ f, if D f then 0 else R f) * y ^ m := by
      intro y
      rw [W, finsum_eq_sum_of_fintype, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro f _
      rw [hsplit]
      have hRf : ((F.edges.filter (· ≠ e)).map fun d =>
          if (d.map f).IsDiag then c else Function.update w e y d).prod = R f := by
        simp only [R]
        congr 1
        apply Multiset.map_congr rfl
        intro d hd
        rw [Multiset.mem_filter] at hd
        rw [Function.update_of_ne hd.2]
      rw [hRf, Function.update_self]
      by_cases hDf : D f
      · simp only [D] at hDf
        simp [D, hDf]
      · simp only [D] at hDf
        simp [D, hDf]
    have hMN : (∑ f, if D f then 0 else R f) = ∑ f, if D f then R f else 0 := by
      rw [← φe.sum_comp]
      apply Finset.sum_congr rfl
      intro f _
      change (if D (φ f) then 0 else R (φ f)) = _
      have : D (φ f) ↔ ¬ D f := hD f
      rw [hR f]
      by_cases hDf : D f
      · rw [if_neg (fun h => (this.mp h) hDf), if_pos hDf]
      · rw [if_pos (this.mpr hDf), if_neg hDf]
    rw [key, key, hMN, ← mul_add, ← mul_add, hxx m]
  · unfold W
    congr 1
    funext f
    congr 1
    apply Multiset.map_congr rfl
    intro d hd
    by_cases hde : d = e
    · subst hde
      have hdiag : d.IsDiag := by
        by_contra hnd
        exact he ⟨hd, hnd⟩
      simp [hdiag.map]
    · rw [Function.update_of_ne hde, Function.update_of_ne hde]

/-- For an acyclic pattern, `W` does not depend on whether every edge is
labelled `x` or every edge is labelled `x'`. -/
theorem W_const (F : Pattern) (hF : F.underlying.IsAcyclic) (c x x' : S)
    (hxx : ∀ m : ℕ, c ^ m + x ^ m = c ^ m + x' ^ m) :
    W F c (fun _ => x) = W F c (fun _ => x') := by
  classical
  have := Fintype.ofFinite F.V
  have h : ∀ A : Finset (Sym2 F.V),
      W F c (fun d => if d ∈ A then x else x') = W F c (fun _ => x') := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert e A heA ih =>
      rw [← ih]
      have h1 : (fun d => if d ∈ insert e A then x else x') =
          Function.update (fun d => if d ∈ A then x else x') e x := by
        funext d
        by_cases hd : d = e
        · subst hd; simp
        · simp [hd]
      have h2 : (fun d => if d ∈ A then x else x') =
          Function.update (fun d => if d ∈ A then x else x') e x' := by
        funext d
        by_cases hd : d = e
        · subst hd; simp [heA]
        · simp [Function.update_of_ne hd]
      rw [h1, W_update F hF c x x' hxx, ← h2]
  have := h Finset.univ
  simpa using this

/-- The separating sentence `∃x₀ ∃x₁ (x₀ ≠ x₁ ∧ E x₀ x₁)`. -/
def sep : Formula := .ex 0 (.ex 1 (.and (.ne 0 1) (.rel 0 1)))

theorem sep_isSentence : sep.IsSentence := by
  simp only [Formula.IsSentence, sep, Formula.freeVars]
  decide

theorem sep_vars : sep.vars.card ≤ 2 := by
  simp [sep, Formula.vars]

theorem sep_qr : sep.qr ≤ 2 := by
  simp [sep, Formula.qr]

theorem sep_value (a c : S) : sep.value (gr a c) = a + a := by
  simp only [Formula.value, sep, Formula.eval]
  show ∑ᶠ (v : Bool) (w : Bool), _ = _
  simp only [finsum_eq_sum_of_fintype, Fintype.sum_bool]
  simp [gr]

/--
---
conclusion: Lax382186.CancellativityNecessary.cancellative
---
If `s + u = t + u` with `s ≠ t`, the two-vertex graphs with loops `t + u` and
edge `s` resp. `t` agree on all counts from forests (each edge is a bridge;
flipping colours across it and Lemma 3.4(2) exchange `s` for `t`), hence on
all patterns of treewidth ≤ 1 / treedepth ≤ 2 (Lemma 2.8), but the sentence
`∃x∃y (x ≠ y ∧ Exy)` gives `s + s ≠ t + t` by torsion-freeness (Theorem 4.8).
-/
theorem cancellative {S : Type} [CommSemiring S] [Nontrivial S]
    (h : (∀ G H : SGraph S,
          HomEquivTw S 1 G H ↔ LogicallyEquivalent S (fun φ => φ.vars.card ≤ 2) G H) ∨
        (∀ G H : SGraph S,
          HomEquivTd S 2 G H ↔ LogicallyEquivalent S (fun φ => φ.qr ≤ 2) G H)) :
    Cancellative S := by
  have htf := Lax382186.TorsionFreenessNecessary.torsionFree h
  intro s t u hst
  by_contra hne
  have hxx : ∀ m : ℕ, (t + u) ^ m + s ^ m = (t + u) ^ m + t ^ m := by
    intro m
    have := Lax382186.PowerPropagation.pow_add_pow_eq s t u m hst
    rw [add_comm, this, add_comm]
  have hhom : ∀ F : Pattern, (F.tw ≤ 1 ∨ F.td ≤ 2) →
      hom F (gr s (t + u)) = hom F (gr t (t + u)) := by
    intro F hF
    rw [hom_gr, hom_gr]
    exact W_const F (Lax382186.LowWidthForests.isAcyclic_of_tw_le_one_or_td_le_two F hF)
      _ _ _ hxx
  have hval : sep.value (gr s (t + u)) = sep.value (gr t (t + u)) := by
    rcases h with h | h
    · exact (h _ _).mp (fun F hF => hhom F (Or.inl hF)) sep sep_isSentence sep_vars
    · exact (h _ _).mp (fun F hF => hhom F (Or.inr hF)) sep sep_isSentence sep_qr
  rw [sep_value, sep_value] at hval
  apply hne
  exact htf 2 s t (by norm_num) (by rw [two_nsmul, two_nsmul]; exact hval)

end Lax382186Proofs.CancellativityNecessary
