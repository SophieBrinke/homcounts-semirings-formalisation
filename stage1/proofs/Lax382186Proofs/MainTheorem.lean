import Lax382186.MainTheorem
import Lax382186.LogicHomCountTranslation
import Lax382186.TorsionFreenessNecessary
import Lax382186.CancellativityNecessary
import Lax382186.LovaszTheorem
import Lax382186.EmbeddingCharacterisations
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Lax382186Proofs.MainTheorem

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.SemiringProperties Lax382186.Embeddings

/-- Primitive positive formulas are existential positive. -/
theorem isExistentialPositive_of_pp :
    ∀ φ : Formula, φ.IsPrimitivePositive → φ.IsExistentialPositive
  | .rel _ _, _ => trivial
  | .eq _ _, _ => trivial
  | .ne _ _, h => h.elim
  | .and φ ψ, h => ⟨isExistentialPositive_of_pp φ h.1, isExistentialPositive_of_pp ψ h.2⟩
  | .or _ _, h => h.elim
  | .ex _ φ, h => isExistentialPositive_of_pp φ h
  | .all _ _, h => h.elim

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

/-- The pattern graph with a single vertex and no edges. -/
def single : Pattern where
  V := Unit
  edges := 0

instance : Unique single.V := inferInstanceAs (Unique Unit)

theorem tw_single : single.tw = 0 := by
  classical
  unfold Pattern.tw
  apply Nat.eq_zero_of_le_zero
  apply Nat.sInf_le
  letI : Fintype single.V := Fintype.ofFinite _
  exact ⟨{ Node := Unit
           tree := ⊥
           isTree := SimpleGraph.IsTree.of_subsingleton
           bag := fun _ => Finset.univ
           vertex_mem_bag := fun _ => ⟨(), Finset.mem_univ _⟩
           edge_mem_bag := fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩
           bag_indices_connected := fun v => by
             have : Nonempty {i : Unit | v ∈ (Finset.univ : Finset single.V)} :=
               ⟨⟨(), by simpa using Subsingleton.elim v default⟩⟩
             exact SimpleGraph.Connected.mk fun u w => by rw [Subsingleton.elim u w] },
    fun _ => by simp⟩

theorem td_single_le_one : single.td ≤ 1 := by
  classical
  unfold Pattern.td
  apply Nat.sInf_le
  refine ⟨⟨fun _ _ => False, ⟨fun _ _ _ h => h.elim⟩, ⟨fun _ h => h⟩,
    fun _ _ _ h => h.1.elim⟩, fun u v h => ?_, fun _ => 0, fun _ _ h => h.elim⟩
  exact absurd (Subsingleton.elim u v) h.ne

theorem hom_single {S : Type} [CommSemiring S] (G : SGraph S) :
    hom single G = Nat.card G.V • (1 : S) := by
  classical
  let _ : Fintype G.V := Fintype.ofFinite _
  unfold hom mapValue
  simp only [single, Multiset.map_zero, Multiset.prod_zero]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
    Nat.card_fun]
  simp

/-- In a cancellative, torsion-free nontrivial semiring, `n • 1 = m • 1`
forces `n = m`. -/
theorem nsmul_one_injective {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) {n m : ℕ}
    (h : n • (1 : S) = m • (1 : S)) : n = m := by
  wlog hnm : n ≤ m generalizing n m
  · exact (this h.symm (by omega)).symm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  exfalso
  have h0 : d • (1 : S) + n • 1 = 0 + n • 1 := by rw [← add_nsmul, add_comm, ← h]; simp
  have h1 := hc _ _ _ h0
  have : d • (1 : S) = d • 0 := by rw [h1, nsmul_zero]
  exact one_ne_zero (ht d 1 0 hd this)

theorem card_eq_of_homEquivSingle {S : Type} [CommSemiring S] [Nontrivial S]
    (hc : Cancellative S) (ht : TorsionFree S) {G H : SGraph S}
    (h : hom single G = hom single H) : Nat.card G.V = Nat.card H.V := by
  rw [hom_single, hom_single] at h
  exact nsmul_one_injective hc ht h

/-- The trivial semiring is cancellative and torsion-free. -/
theorem trivial_cancellative_torsionFree {S : Type} [CommSemiring S] [Subsingleton S] :
    Cancellative S ∧ TorsionFree S :=
  ⟨fun _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ _ _ => Subsingleton.elim _ _⟩

/--
---
conclusion: Lax382186.MainTheorem.existentialPositive
---
Theorem 4.1(1) turns a distinguishing pattern into a distinguishing primitive
positive sentence with the right number of variables or quantifier rank, and
Theorem 4.1(2) turns a distinguishing existential positive sentence into a
linear combination of homomorphism counts from patterns of bounded treewidth
and treedepth, one of which must distinguish.
-/
theorem existentialPositive (S : Type) [CommSemiring S] :
    (∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive ∧ φ.vars.card ≤ k + 1) G H ↔
        HomEquivTw S k G H) ∧
    (∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive ∧ φ.qr ≤ k) G H ↔
        HomEquivTd S k G H) := by
  constructor
  · intro k G H
    constructor
    · intro h F hF
      obtain ⟨⟨φ, hpp, hs, hv, hφ⟩, -⟩ :=
        Lax382186.LogicHomCountTranslation.homCount_formulas (S := S) F
      rw [← hφ G, ← hφ H]
      exact h φ hs ⟨isExistentialPositive_of_pp φ hpp, by omega⟩
    · rintro h φ hs ⟨he, hv⟩
      obtain ⟨m, F, α, hF, hsum⟩ :=
        Lax382186.LogicHomCountTranslation.existentialPositive (S := S) k φ.qr φ he hs hv le_rfl
      rw [← hsum G, ← hsum H]
      exact Finset.sum_congr rfl fun i _ => by rw [h (F i) (hF i).1]
  · intro k G H
    constructor
    · intro h F hF
      obtain ⟨-, ⟨ψ, hpp, hs, hq, hψ⟩⟩ :=
        Lax382186.LogicHomCountTranslation.homCount_formulas (S := S) F
      rw [← hψ G, ← hψ H]
      exact h ψ hs ⟨isExistentialPositive_of_pp ψ hpp, by have : F.td ≤ k := hF; omega⟩
    · rintro h φ hs ⟨he, hq⟩
      obtain ⟨m, F, α, hF, hsum⟩ :=
        Lax382186.LogicHomCountTranslation.existentialPositive (S := S) φ.vars.card k φ he hs
          (Nat.le_succ _) hq
      rw [← hsum G, ← hsum H]
      exact Finset.sum_congr rfl fun i _ => by rw [h (F i) (hF i).2]

/--
---
conclusion: Lax382186.MainTheorem.variables_treewidth
---
Sufficiency: Theorem 4.1(1) for one direction, and Theorem 4.1(4) for the
other, applied to the embedding into a `ℚ`-algebra given by Proposition 3.7(2);
graphs of different sizes are already distinguished by the one-vertex pattern.
Necessity: Theorems 4.8 and 4.9 for `k = 1`. The last equivalence is
Proposition 3.7(2).
-/
theorem variables_treewidth (S : Type) [CommSemiring S] :
    ((∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.vars.card ≤ k + 1) G H ↔ HomEquivTw S k G H) ↔
        Cancellative S ∧ TorsionFree S) ∧
    (Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨⟨fun _ => trivial_cancellative_torsionFree, fun _ k G H =>
      ⟨fun _ F _ => Subsingleton.elim _ _, fun _ φ _ _ => Subsingleton.elim _ _⟩⟩,
      Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S⟩
  refine ⟨⟨fun h => ?_, fun ⟨hc, ht⟩ => ?_⟩,
    Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S⟩
  · have h1 : ∀ G H : SGraph S,
        HomEquivTw S 1 G H ↔ LogicallyEquivalent S (fun φ => φ.vars.card ≤ 2) G H :=
      fun G H => (h 1 G H).symm
    exact ⟨Lax382186.CancellativityNecessary.cancellative (Or.inl h1),
      Lax382186.TorsionFreenessNecessary.torsionFree (Or.inl h1)⟩
  · obtain ⟨A, _, _, ι, hι⟩ :=
      (Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S).1 ⟨hc, ht⟩
    intro k G H
    constructor
    · intro h F hF
      obtain ⟨⟨φ, -, hs, hv, hφ⟩, -⟩ :=
        Lax382186.LogicHomCountTranslation.homCount_formulas (S := S) F
      rw [← hφ G, ← hφ H]
      exact h φ hs (by omega)
    · intro h φ hs hv
      have hn := card_eq_of_homEquivSingle hc ht (h single (show single.tw ≤ k by rw [tw_single]; omega))
      obtain ⟨m, F, α, hF, hsum⟩ :=
        Lax382186.LogicHomCountTranslation.full hc ht ι hι k φ.qr φ hs hv le_rfl
          (Nat.card G.V)
      apply hι
      rw [← hsum G rfl, ← hsum H hn.symm]
      exact Finset.sum_congr rfl fun i _ => by rw [h (F i) (hF i).1]

/--
---
conclusion: Lax382186.MainTheorem.quantifierRank_treedepth
---
As for the variable version, with quantifier rank and treedepth: Theorem
4.1(1) and 4.1(4) with Proposition 3.7(2) for sufficiency (sentences have
quantifier rank at least one, so the one-vertex pattern is available), and
Theorems 4.8 and 4.9 for `k = 2` for necessity.
-/
theorem quantifierRank_treedepth (S : Type) [CommSemiring S] :
    ((∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => φ.qr ≤ k) G H ↔ HomEquivTd S k G H) ↔
        Cancellative S ∧ TorsionFree S) ∧
    (Cancellative S ∧ TorsionFree S ↔ EmbedsIntoQAlgebra S) := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨⟨fun _ => trivial_cancellative_torsionFree, fun _ k G H =>
      ⟨fun _ F _ => Subsingleton.elim _ _, fun _ φ _ _ => Subsingleton.elim _ _⟩⟩,
      Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S⟩
  refine ⟨⟨fun h => ?_, fun ⟨hc, ht⟩ => ?_⟩,
    Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S⟩
  · have h2 : ∀ G H : SGraph S,
        HomEquivTd S 2 G H ↔ LogicallyEquivalent S (fun φ => φ.qr ≤ 2) G H :=
      fun G H => (h 2 G H).symm
    exact ⟨Lax382186.CancellativityNecessary.cancellative (Or.inr h2),
      Lax382186.TorsionFreenessNecessary.torsionFree (Or.inr h2)⟩
  · obtain ⟨A, _, _, ι, hι⟩ :=
      (Lax382186.EmbeddingCharacterisations.cancellative_torsionFree_iff S).1 ⟨hc, ht⟩
    intro k G H
    constructor
    · intro h F hF
      obtain ⟨-, ⟨ψ, -, hs, hq, hψ⟩⟩ :=
        Lax382186.LogicHomCountTranslation.homCount_formulas (S := S) F
      rw [← hψ G, ← hψ H]
      exact h ψ hs (show ψ.qr ≤ k by have : F.td ≤ k := hF; omega)
    · intro h φ hs hq
      have h1 := one_le_qr hs
      have hn := card_eq_of_homEquivSingle hc ht
        (h single (show single.td ≤ k from le_trans td_single_le_one (by omega)))
      obtain ⟨m, F, α, hF, hsum⟩ :=
        Lax382186.LogicHomCountTranslation.full hc ht ι hι φ.vars.card k φ hs
          (Nat.le_succ _) hq (Nat.card G.V)
      apply hι
      rw [← hsum G rfl, ← hsum H hn.symm]
      exact Finset.sum_congr rfl fun i _ => by rw [h (F i) (hF i).2]

/--
---
conclusion: Lax382186.MainTheorem.isomorphism
---
Theorem 5.2 and Proposition 3.7(3).
-/
theorem isomorphism (S : Type) [CommSemiring S] :
    ((∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) ↔ MultisetPowerSumProperty S) ∧
    (MultisetPowerSumProperty S ↔ EmbedsIntoCharZeroField S) :=
  ⟨Lax382186.LovaszTheorem.homEquiv_iff_isomorphic_iff,
    Lax382186.EmbeddingCharacterisations.powerSumProperty_iff S⟩

end Lax382186Proofs.MainTheorem
