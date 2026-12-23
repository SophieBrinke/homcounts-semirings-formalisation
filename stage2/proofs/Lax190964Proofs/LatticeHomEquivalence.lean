import Lax190964.LatticeHomEquivalence
import Lax190964.PrimeIdealTheorem
import Lax382186.HomCountsCommute
import Mathlib.Order.PrimeIdeal

namespace Lax190964Proofs.LatticeHomEquivalence

open Lax382186.SGraphs Lax382186.HomomorphismCounts Lax190964.LatticeSemirings

section

variable {L₀ : Type} [DistribLattice L₀] [BoundedOrder L₀]

open Classical in
/-- The semiring homomorphism `h_P : L₀ → 𝔹` of a prime ideal `P` of the lattice
`L₀`, with `h_P⁻¹(0) = P`. -/
noncomputable def primeHom (P : Order.Ideal (LatticeSemiring L₀)) (hP : P.IsPrime) :
    LatticeSemiring L₀ →+* Boolean where
  toFun x := decide (x ∉ P)
  map_zero' := by
    show decide ((⊥ : LatticeSemiring L₀) ∉ P) = false
    simp [Order.Ideal.bot_mem]
  map_one' := by
    show decide ((⊤ : LatticeSemiring L₀) ∉ P) = true
    simpa using hP.toIsProper.top_notMem
  map_add' x y := by
    show decide ((x ⊔ y) ∉ P) = (decide (x ∉ P) ⊔ decide (y ∉ P) : Bool)
    rw [Order.Ideal.sup_mem_iff]
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [hx, hy]
  map_mul' x y := by
    show decide ((x ⊓ y) ∉ P) = (decide (x ∉ P) ⊓ decide (y ∉ P) : Bool)
    have h : (x ⊓ y) ∈ P ↔ x ∈ P ∨ y ∈ P :=
      ⟨hP.mem_or_mem, fun h => h.elim (fun hx => P.lower inf_le_left hx)
        (fun hy => P.lower inf_le_right hy)⟩
    rw [h]
    by_cases hx : x ∈ P <;> by_cases hy : y ∈ P <;> simp [hx, hy]

open Classical in
lemma primeHom_of_notMem (P : Order.Ideal (LatticeSemiring L₀)) (hP : P.IsPrime)
    {x : LatticeSemiring L₀} (hx : x ∉ P) : primeHom P hP x = true := by
  show decide (x ∉ P) = true
  simpa using hx

open Classical in
lemma primeHom_of_mem (P : Order.Ideal (LatticeSemiring L₀)) (hP : P.IsPrime)
    {x : LatticeSemiring L₀} (hx : x ∈ P) : primeHom P hP x = false := by
  show decide (x ∉ P) = false
  simpa using hx

end

/--
---
conclusion: Lax190964.LatticeHomEquivalence.homEquiv_iff
---
By Prop 2.5 counts commute with `ι` and with every `f`, and `ι` is injective, so the left side
says `hom(F, G) = hom(F, H)` in `L₀` for all `F`. Conversely, if these differ, the prime ideal
theorem gives a prime ideal separating them, and its homomorphism `h_P : L₀ → 𝔹` separates
the Boolean counts.
-/
theorem homEquiv_iff {L L₀ : Type} [DistribLattice L] [BoundedOrder L] [Nontrivial L]
    [DistribLattice L₀] [BoundedOrder L₀] [Nontrivial L₀]
    (ι : LatticeSemiring L₀ →+* LatticeSemiring L) (hι : Function.Injective ι)
    (G H : SGraph (LatticeSemiring L₀)) :
    HomEquiv (LatticeSemiring L) (G.map ι) (H.map ι) ↔
      ∀ f : LatticeSemiring L₀ →+* Boolean, HomEquiv Boolean (G.map f) (H.map f) := by
  -- Reduce to `≡` over `L₀`.
  have key : HomEquiv (LatticeSemiring L) (G.map ι) (H.map ι) ↔
      ∀ F, hom F G = hom F H := by
    constructor
    · intro h F
      apply hι
      rw [← Lax382186.HomCountsCommute.hom_map, ← Lax382186.HomCountsCommute.hom_map]
      exact h F trivial
    · intro h F _
      rw [Lax382186.HomCountsCommute.hom_map, Lax382186.HomCountsCommute.hom_map, h F]
  rw [key]
  constructor
  · intro h f F _
    rw [Lax382186.HomCountsCommute.hom_map, Lax382186.HomCountsCommute.hom_map, h F]
  · intro h F
    by_contra hne
    -- Separate the two counts by a prime ideal.
    have hsep : ∃ a b : LatticeSemiring L₀, ¬ a ≤ b ∧
        ((a = hom F G ∧ b = hom F H) ∨ (a = hom F H ∧ b = hom F G)) := by
      by_cases h1 : hom F G ≤ hom F H
      · refine ⟨hom F H, hom F G, fun h2 => hne (le_antisymm h1 h2), Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨hom F G, hom F H, h1, Or.inl ⟨rfl, rfl⟩⟩
    obtain ⟨a, b, hab, hcases⟩ := hsep
    obtain ⟨P, hP, haP, hbP⟩ :=
      Lax190964.PrimeIdealTheorem.exists_prime_ideal (L := LatticeSemiring L₀) hab
    have hf := h (primeHom P hP) F trivial
    rw [Lax382186.HomCountsCommute.hom_map, Lax382186.HomCountsCommute.hom_map] at hf
    have ha := primeHom_of_notMem P hP haP
    have hb := primeHom_of_mem P hP hbP
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ha, hb] at hf; exact Bool.noConfusion hf
    · rw [ha, hb] at hf; exact Bool.noConfusion hf.symm

end Lax190964Proofs.LatticeHomEquivalence
