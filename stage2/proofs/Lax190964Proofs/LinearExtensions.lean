import Lax190964.LinearExtensions
import Mathlib.Order.Extension.Linear
import Mathlib.Data.Prod.Lex

namespace Lax190964Proofs.LinearExtensions

open Classical in
/-- The key of `t` in the ordinal sum `D ⊕ U`, where `U = {t | s ≤ t}` and
`D` is its complement, each ordered by a fixed linear extension of `≤`. -/
noncomputable def key {L : Type} [PartialOrder L] (s : L) (t : L) :
    Bool ×ₗ LinearExtension L :=
  toLex (decide (s ≤ t), toLinearExtension t)

lemma key_injective {L : Type} [PartialOrder L] (s : L) : Function.Injective (key s) := by
  intro a b h
  have := congrArg (fun p => (ofLex p).2) h
  exact this

/--
---
conclusion: Lax190964.LinearExtensions.exists_linearExtension
---
Take a linear extension of `≤` (Mathlib's `LinearExtension`, via Szpilrajn) and form the
ordinal sum of `D = {t | s ≰ t}` below `U = {t | s ≤ t}`: compare lexicographically by
`(s ≤ t, t)`. Since `U` is upward closed this still extends `≤`, and every `t ∈ D` lies
below `s ∈ U`.
-/
theorem exists_linearExtension {L : Type} [DistribLattice L] [BoundedOrder L]
    [Nontrivial L] [Finite L] (s : L) :
    ∃ r : L → L → Prop,
      (∀ a, r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      (∀ a b, r a b → r b a → a = b) ∧ (∀ a b, r a b ∨ r b a) ∧
      (∀ a b, a ≤ b → r a b) ∧ ∀ t, ¬ s ≤ t → r t s := by
  classical
  refine ⟨fun a b => key s a ≤ key s b, fun a => le_rfl,
    fun a b c hab hbc => le_trans hab hbc,
    fun a b hab hba => key_injective s (le_antisymm hab hba),
    fun a b => le_total _ _, ?_, ?_⟩
  · intro a b hab
    simp only [key]
    rw [Prod.Lex.toLex_le_toLex]
    by_cases ha : s ≤ a
    · have hb : s ≤ b := le_trans ha hab
      right
      exact ⟨by simp [ha, hb], toLinearExtension.monotone hab⟩
    · by_cases hb : s ≤ b
      · left
        simp [ha, hb]
      · right
        exact ⟨by simp [ha, hb], toLinearExtension.monotone hab⟩
  · intro t ht
    simp only [key]
    rw [Prod.Lex.toLex_le_toLex]
    left
    simp [ht]

end Lax190964Proofs.LinearExtensions
