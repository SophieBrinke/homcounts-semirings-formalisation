import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Setoid.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
---
title: Möbius inversion over the partition lattice
type: lemma
---
For a partition $\pi$ of a finite set $A$, write $A/\pi$ for its set of
blocks and let
$$\mu_\pi = (-1)^{|A| - |A/\pi|} \prod_{P \in A/\pi} (|P| - 1)!$$
be the Möbius function of the partition lattice (Frucht–Rota–Schützenberger).
Let $A$ and $I$ be finite sets, $M$ a module over a ring, and $p_h \in M$
for every map $h \colon A \to I$. Then
$$\sum_{h \colon A \to I} p_h = \sum_{\pi} \sum_{h \colon A/\pi \hookrightarrow I} p_{h \circ \pi},
\qquad
\sum_{h \colon A \hookrightarrow I} p_h = \sum_{\pi} \mu_\pi \sum_{h \colon A/\pi \to I} p_{h \circ \pi},$$
where $\pi$ ranges over the partitions of $A$, $\hookrightarrow$ denotes
injective maps, and $h \circ \pi$ is the map $A \to I$ sending $a$ to the
image of its block. This is Lemma C.2 (Dawar, Pago and Seppelt, Lemma A.2).

# Formalization notes

A partition of `A` is an equivalence relation `π : Setoid A`; its blocks
form the quotient `Quotient π`, and `Quotient.mk π a` is the block of `a`.
Since $\mu_\pi$ is an integer, the statement only uses the action of
$\mathbb Z$ on $M$; it is stated for every additive commutative group $M$,
which covers modules over any ring.
-/

namespace Lax382186.PartitionInversion

/-- The Möbius function `μ_π = (-1)^{|A| - |A/π|} ∏_{P ∈ A/π} (|P| - 1)!` of
the partition lattice. -/
noncomputable def moebius {A : Type} (π : Setoid A) : ℤ :=
  (-1) ^ (Nat.card A - Nat.card (Quotient π)) *
    ∏ᶠ P : Quotient π, ((Nat.card {a : A // Quotient.mk π a = P} - 1).factorial : ℤ)

/-- Every map factors uniquely as the quotient map of a partition followed by
an injective map. -/
axiom sum_eq_sum_injective {A I M : Type} [Finite A] [Finite I] [AddCommGroup M]
    (p : (A → I) → M) :
    ∑ᶠ h : A → I, p h =
      ∑ᶠ π : Setoid A, ∑ᶠ (h : Quotient π → I) (_ : Function.Injective h),
        p (h ∘ Quotient.mk π)

/-- Möbius inversion: the sum over injective maps. -/
axiom sum_injective_eq {A I M : Type} [Finite A] [Finite I] [AddCommGroup M]
    (p : (A → I) → M) :
    ∑ᶠ (h : A → I) (_ : Function.Injective h), p h =
      ∑ᶠ π : Setoid A, moebius π • ∑ᶠ h : Quotient π → I, p (h ∘ Quotient.mk π)

end Lax382186.PartitionInversion
