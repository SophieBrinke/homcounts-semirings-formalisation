import Lax382186.SGraphs
import Mathlib.Data.Finset.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
---
title: Counting logic
type: definition
---
*Counting logic* $\mathcal C$ is first-order logic over the vocabulary
$\{E\}$ with equality, unrestricted negation and the counting quantifiers
$\exists^{\geq i} x$ for $i \in \mathbb N$, where $\exists^{\geq i} x\,\varphi$
states that at least $i$ vertices satisfy $\varphi$. Its formulas are
evaluated in classical (Boolean) graphs. The fragments $\mathcal C^k$ and
$\mathcal C_q$ consist of the formulas with at most $k$ distinct variables
and of quantifier rank at most $q$, respectively, and $G \equiv_{\mathcal L} H$
means that $G$ and $H$ satisfy the same sentences of the fragment
$\mathcal L$.

An $\mathbb N$-graph whose annotations all lie in $\{0, 1\}$ is read as the
classical graph in which $u$ and $v$ are adjacent if $\pi(u,v) = 1$; loops
are allowed.

# Formalization notes

The formulas are built from $Exy$, $x = y$, $\neg$, $\wedge$ and
$\exists^{\geq i}$; the other connectives and $\forall$ are expressible as
usual. The graph read off an $\mathbb N$-graph relates $u$ and $v$ when
$\pi(u, v) \neq 0$, which for annotations in $\{0,1\}$ means $\pi(u,v) = 1$.
Variables, assignments, `vars`, `qr` and sentences follow the conventions of
the concept on first-order logic with semiring semantics; the counting
quantifier `∃^{≥ i}` counts towards the quantifier rank like any other
quantifier.
-/

namespace Lax382186.CountingLogic

open Lax382186.SGraphs

/-- Formulas of counting logic over `{E}` in the variables `x₀, x₁, …`. -/
inductive CFormula : Type
  /-- The relational atom `E xᵢ xⱼ`. -/
  | rel (i j : ℕ) : CFormula
  /-- The equality atom `xᵢ = xⱼ`. -/
  | eq (i j : ℕ) : CFormula
  /-- Negation `¬φ`. -/
  | not (φ : CFormula) : CFormula
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : CFormula) : CFormula
  /-- The counting quantifier `∃^{≥ n} xᵢ φ`. -/
  | exGe (n i : ℕ) (φ : CFormula) : CFormula

namespace CFormula

/-- `φ` holds in the classical graph underlying the `ℕ`-graph `G` under the
assignment `a`. -/
def Holds (G : SGraph ℕ) : CFormula → (ℕ → G.V) → Prop
  | rel i j, a => G.π (a i) (a j) ≠ 0
  | eq i j, a => a i = a j
  | not φ, a => ¬ Holds G φ a
  | and φ ψ, a => Holds G φ a ∧ Holds G ψ a
  | exGe n i φ, a => n ≤ Nat.card {v : G.V // Holds G φ (Function.update a i v)}

/-- The free variables. -/
def freeVars : CFormula → Finset ℕ
  | rel i j | eq i j => {i, j}
  | not φ => freeVars φ
  | and φ ψ => freeVars φ ∪ freeVars ψ
  | exGe _ i φ => (freeVars φ).erase i

/-- All variables occurring in the formula, free or bound. -/
def vars : CFormula → Finset ℕ
  | rel i j | eq i j => {i, j}
  | not φ => vars φ
  | and φ ψ => vars φ ∪ vars ψ
  | exGe _ i φ => insert i (vars φ)

/-- The quantifier rank. -/
def qr : CFormula → ℕ
  | rel _ _ | eq _ _ => 0
  | not φ => qr φ
  | and φ ψ => max (qr φ) (qr ψ)
  | exGe _ _ φ => qr φ + 1

/-- A sentence has no free variables. -/
def IsSentence (φ : CFormula) : Prop :=
  φ.freeVars = ∅

/-- The sentence `φ` holds in `G` (at an arbitrary assignment, on which it
does not depend). -/
def Models (G : SGraph ℕ) (φ : CFormula) : Prop :=
  φ.Holds G fun _ => Classical.arbitrary G.V

end CFormula

/-- `G ≡_𝓛 H`: `G` and `H` satisfy the same sentences of the fragment `𝓛`
of counting logic. -/
def CEquivalent (𝓛 : CFormula → Prop) (G H : SGraph ℕ) : Prop :=
  ∀ φ : CFormula, φ.IsSentence → 𝓛 φ → (φ.Models G ↔ φ.Models H)

end Lax382186.CountingLogic
