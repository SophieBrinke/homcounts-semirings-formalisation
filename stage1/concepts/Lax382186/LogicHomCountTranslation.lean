import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic
import Lax382186.SemiringProperties
import Mathlib.Algebra.Algebra.Defs
import Mathlib.Algebra.Ring.Rat

/-!
---
title: Translating between logic and homomorphism counts
type: theorem
---
Let $S$ be a commutative semiring.
1. For every pattern graph $F$ there are primitive positive sentences
   $\varphi_F$ with at most $\mathrm{tw}(F) + 1$ variables and $\psi_F$ with
   $\mathrm{qr}(\psi_F) = \mathrm{td}(F)$ such that
   $\pi_G[\![\varphi_F]\!] = \pi_G[\![\psi_F]\!] = \hom_S(F, G)$ for every
   $S$-graph $G$.
2. Let $k, q \in \mathbb N$ and $\varphi$ an existential positive sentence
   with at most $k + 1$ variables and of quantifier rank at most $q$. There
   are pattern graphs $F_1, \dots, F_m$ of treewidth at most $k$ and
   treedepth at most $q$ and coefficients $\alpha_i \in \mathbb N$ such that
   $\sum_i \alpha_i * \hom_S(F_i, G) = \pi_G[\![\varphi]\!]$ for every
   $S$-graph $G$.
3. If $S$ is cancellative and $\iota \colon S \to R$ is an embedding into a
   commutative ring, then 2 also holds for existential sentences $\varphi$
   (which may contain disequality atoms), with coefficients
   $\alpha_i \in \mathbb Z$ and
   $\sum_i \alpha_i * \iota(\hom_S(F_i, G)) = \iota(\pi_G[\![\varphi]\!])$.
4. If $S$ is cancellative and torsion-free and $\iota \colon S \to A$ is an
   embedding into a commutative $\mathbb Q$-algebra, then for every sentence
   $\varphi$ of $\mathrm{FO}$ with at most $k + 1$ variables and of
   quantifier rank at most $q$, and every $n \in \mathbb N$, there are
   pattern graphs $F_1, \dots, F_m$ of treewidth at most $k$ and treedepth at
   most $q$ and coefficients $\alpha_i \in \mathbb Q$ such that
   $\sum_i \alpha_i \cdot \iota(\hom_S(F_i, G)) = \iota(\pi_G[\![\varphi]\!])$
   for every $S$-graph $G$ with $n$ vertices.

This is Theorem 4.1; items 3 and 4 are stated for arbitrary embeddings
(the paper uses the Grothendieck ring of $S$ and its rationalisation).
-/

namespace Lax382186.LogicHomCountTranslation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.SemiringProperties

variable {S : Type} [CommSemiring S] [Nontrivial S]

/-- Item 1. -/
axiom homCount_formulas (F : Pattern) :
    (∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.vars.card ≤ F.tw + 1 ∧
      ∀ G : SGraph S, φ.value G = hom F G) ∧
    (∃ ψ : Formula, ψ.IsPrimitivePositive ∧ ψ.IsSentence ∧ ψ.qr = F.td ∧
      ∀ G : SGraph S, ψ.value G = hom F G)

/-- Item 2. -/
axiom existentialPositive (k q : ℕ) (φ : Formula) (hφ : φ.IsExistentialPositive)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℕ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, ∑ i, α i • hom (F i) G = φ.value G

/-- Item 3. -/
axiom existential (hS : Cancellative S) {R : Type} [CommRing R] (ι : S →+* R)
    (hι : Function.Injective ι) (k q : ℕ) (φ : Formula) (hφ : φ.IsExistential)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℤ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, ∑ i, α i • ι (hom (F i) G) = ι (φ.value G)

/-- Item 4. -/
axiom full (hc : Cancellative S) (ht : TorsionFree S) {A : Type} [CommRing A]
    [Algebra ℚ A] (ι : S →+* A) (hι : Function.Injective ι) (k q : ℕ) (φ : Formula)
    (hs : φ.IsSentence) (hk : φ.vars.card ≤ k + 1) (hq : φ.qr ≤ q) (n : ℕ) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℚ),
      (∀ i, (F i).tw ≤ k ∧ (F i).td ≤ q) ∧
      ∀ G : SGraph S, Nat.card G.V = n → ∑ i, α i • ι (hom (F i) G) = ι (φ.value G)

end Lax382186.LogicHomCountTranslation
