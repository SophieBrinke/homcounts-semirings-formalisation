import Lax382186.IsomorphismVsEquivalence
import Lax382186.MainTheorem

namespace Lax382186Proofs.IsomorphismVsEquivalence

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.SemiringProperties

variable {S : Type} [CommSemiring S]

/-- Indistinguishability over all patterns is indistinguishability over
patterns of treewidth at most `k`, for every `k`. -/
theorem homEquiv_iff_forall_tw (G H : SGraph S) :
    HomEquiv S G H ↔ ∀ k, HomEquivTw S k G H :=
  ⟨fun h _ F _ => h F trivial, fun h F _ => h F.tw F le_rfl⟩

/-- Equivalence in a fragment is equivalence in all its `k`-variable
parts. -/
theorem equiv_iff_forall_vars (𝓛 : Formula → Prop) (G H : SGraph S) :
    LogicallyEquivalent S 𝓛 G H ↔
      ∀ k, LogicallyEquivalent S (fun φ => 𝓛 φ ∧ φ.vars.card ≤ k + 1) G H :=
  ⟨fun h _ φ hs hφ => h φ hs hφ.1,
   fun h φ hs hφ => h φ.vars.card φ hs ⟨hφ, Nat.le_succ _⟩⟩

/-- Under a characterisation of `𝓛`-equivalence by treewidth-bounded counts,
`𝓛`-equivalence coincides with isomorphism iff `≡^S` does. -/
theorem iso_iff_of_tw (𝓛 : Formula → Prop)
    (h : ∀ (k : ℕ) (G H : SGraph S),
      LogicallyEquivalent S (fun φ => 𝓛 φ ∧ φ.vars.card ≤ k + 1) G H ↔ HomEquivTw S k G H) :
    (∀ G H : SGraph S, LogicallyEquivalent S 𝓛 G H ↔ G.Isomorphic H) ↔
      (∀ G H : SGraph S, HomEquiv S G H ↔ G.Isomorphic H) := by
  have key : ∀ G H : SGraph S, LogicallyEquivalent S 𝓛 G H ↔ HomEquiv S G H := by
    intro G H
    rw [equiv_iff_forall_vars, homEquiv_iff_forall_tw]
    exact forall_congr' fun k => h k G H
  exact forall₂_congr fun G H => by rw [key]

/--
---
conclusion: Lax382186.IsomorphismVsEquivalence.fo_equivalent_iff_isomorphic
---
By Theorem 1.1(2), FO-equivalence coincides with `≡^S` for cancellative,
torsion-free `S`, and by Theorem 1.1(4), `≡^S` coincides with isomorphism
exactly when `S` has the multiset power sum property.
-/
theorem fo_equivalent_iff_isomorphic (hc : Cancellative S) (ht : TorsionFree S) :
    (∀ G H : SGraph S, LogicallyEquivalent S (fun _ => True) G H ↔ G.Isomorphic H) ↔
      MultisetPowerSumProperty S := by
  have h2 := ((Lax382186.MainTheorem.variables_treewidth S).1).2 ⟨hc, ht⟩
  rw [← (Lax382186.MainTheorem.isomorphism S).1]
  apply iso_iff_of_tw
  intro k G H
  simpa using h2 k G H

/--
---
conclusion: Lax382186.IsomorphismVsEquivalence.existentialPositive_equivalent_iff_isomorphic
---
By Theorem 1.1(1), existential positive equivalence coincides with `≡^S`, and
by Theorem 1.1(4), `≡^S` coincides with isomorphism exactly when `S` has the
multiset power sum property.
-/
theorem existentialPositive_equivalent_iff_isomorphic :
    (∀ G H : SGraph S,
      LogicallyEquivalent S (fun φ => φ.IsExistentialPositive) G H ↔ G.Isomorphic H) ↔
      MultisetPowerSumProperty S := by
  rw [← (Lax382186.MainTheorem.isomorphism S).1]
  exact iso_iff_of_tw _ (Lax382186.MainTheorem.existentialPositive S).1

end Lax382186Proofs.IsomorphismVsEquivalence
