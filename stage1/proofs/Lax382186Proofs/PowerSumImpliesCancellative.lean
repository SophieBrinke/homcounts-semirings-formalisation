import Lax382186.PowerSumImpliesCancellative
import Lax382186.PowerPropagation
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

namespace Lax382186Proofs.PowerSumImpliesCancellative

open Lax382186.SemiringProperties

/--
---
conclusion: Lax382186.PowerSumImpliesCancellative.cancellative_and_torsionFree
---
By contraposition. A failure `s + u = t + u`, `s ≠ t` of cancellativity makes
the multisets `{s, t + u}` and `{t, t + u}` indistinguishable by Lemma 3.4(2);
a torsion `n * s = n * t`, `s ≠ t` makes `n` copies of `s` and `n` copies of
`t` indistinguishable by Lemma 3.4(1).
-/
theorem cancellative_and_torsionFree {S : Type} [CommSemiring S] [Nontrivial S]
    (h : MultisetPowerSumProperty S) :
    Cancellative S ∧ TorsionFree S := by
  constructor
  · intro s t u hst
    by_contra hne
    obtain ⟨k, hk⟩ := h ({s, t + u} : Multiset S) {t, t + u} (by
      intro he
      apply hne
      have : ({s, t + u} : Multiset S) = s ::ₘ {t + u} := rfl
      have h' : ({t, t + u} : Multiset S) = t ::ₘ {t + u} := rfl
      rw [this, h'] at he
      exact (Multiset.cons_inj_left _).mp he)
    apply hk
    simpa using Lax382186.PowerPropagation.pow_add_pow_eq s t u k hst
  · intro n s t hn hst
    by_contra hne
    obtain ⟨k, hk⟩ := h (Multiset.replicate n s) (Multiset.replicate n t) (by
      intro he
      apply hne
      have := congrArg (fun A : Multiset S => s ∈ A) he
      simp only [Multiset.mem_replicate, ne_eq] at this
      have hn' : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
      simpa [hn'] using this)
    apply hk
    simpa [Multiset.map_replicate, Multiset.sum_replicate] using
      Lax382186.PowerPropagation.nsmul_pow_eq s t n k hst

end Lax382186Proofs.PowerSumImpliesCancellative
