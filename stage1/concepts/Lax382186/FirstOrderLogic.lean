import Lax382186.SGraphs
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Basic

/-!
---
title: First-order logic with semiring semantics
type: definition
---
The logic $\mathrm{FO}$ consists of the negation-free first-order formulas
over the vocabulary $\{E\}$ with equality and disequality atoms: they are
built from the atoms $Exy$, $x = y$ and $x \neq y$ by $\wedge$, $\vee$,
$\exists x$ and $\forall x$. A variable may be quantified again after it
has been used.

Let $G = (V, \pi_G)$ be an $S$-graph and $\bar v$ an assignment of vertices
to the variables. The *semiring semantics* $\pi_G[\![\varphi(\bar v)]\!] \in S$
is defined inductively by
- $\pi_G[\![E v_i v_j]\!] = \pi_G(v_i, v_j)$,
- $\pi_G[\![v_i = v_j]\!] = 1$ if $v_i = v_j$ and $0$ otherwise, and
  $\pi_G[\![v_i \neq v_j]\!] = 0$ if $v_i = v_j$ and $1$ otherwise,
- $\pi_G[\![\psi \vee \theta]\!] = \pi_G[\![\psi]\!] + \pi_G[\![\theta]\!]$ and
  $\pi_G[\![\psi \wedge \theta]\!] = \pi_G[\![\psi]\!] \cdot \pi_G[\![\theta]\!]$,
- $\pi_G[\![\exists x\, \psi(x)]\!] = \sum_{a \in V} \pi_G[\![\psi(a)]\!]$ and
  $\pi_G[\![\forall x\, \psi(x)]\!] = \prod_{a \in V} \pi_G[\![\psi(a)]\!]$.

The *quantifier rank* $\mathrm{qr}(\varphi)$ is the largest number of
nested quantifiers in $\varphi$. A formula is in the *$k$-variable fragment*
$\mathrm{FO}^k$ if at most $k$ distinct variables occur in it, free or
bound, and in $\mathrm{FO}_q$ if its quantifier rank is at most $q$.
A sentence is a formula without free variables. The fragments
$$\mathrm{pp} \subseteq \exists\mathrm{FO}^{+} \subseteq \exists\mathrm{FO} \subseteq \mathrm{FO}$$
are the *existential* formulas (no $\forall$), the *existential positive*
formulas (additionally no $\neq$), and the *primitive positive* formulas
(additionally no $\vee$).

For a fragment $\mathcal L$, two $S$-graphs are *$\mathcal L$-equivalent*,
$G \equiv^S_{\mathcal L} H$, if $\pi_G[\![\varphi]\!] = \pi_H[\![\varphi]\!]$
for every sentence $\varphi \in \mathcal L$.

# Formalization notes

The variables are $x_0, x_1, x_2, \dots$, indexed by natural numbers, and an
assignment is a map from `ℕ` to the vertices. `Function.update a x v`
changes the value of the variable `x` to `v`. The value of a sentence does
not depend on the assignment; `Formula.value` evaluates it at an arbitrary
one, which exists since $S$-graphs are non-empty. A fragment is a predicate
on formulas.
-/

namespace Lax382186.FirstOrderLogic

open Lax382186.SGraphs

/-- Negation-free first-order formulas over `{E}` with equality and
disequality, in the variables `x₀, x₁, …`. -/
inductive Formula : Type
  /-- The relational atom `E xᵢ xⱼ`. -/
  | rel (i j : ℕ) : Formula
  /-- The equality atom `xᵢ = xⱼ`. -/
  | eq (i j : ℕ) : Formula
  /-- The disequality atom `xᵢ ≠ xⱼ`. -/
  | ne (i j : ℕ) : Formula
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula) : Formula
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : Formula) : Formula
  /-- Existential quantification `∃ xᵢ φ`. -/
  | ex (i : ℕ) (φ : Formula) : Formula
  /-- Universal quantification `∀ xᵢ φ`. -/
  | all (i : ℕ) (φ : Formula) : Formula

namespace Formula

open Classical in
/-- The semiring semantics `π_G⟦φ⟧` of `φ` in the `S`-graph `G` under the
assignment `a` of vertices to variables. -/
noncomputable def eval {S : Type} [CommSemiring S] (G : SGraph S) :
    Formula → (ℕ → G.V) → S
  | rel i j, a => G.π (a i) (a j)
  | eq i j, a => if a i = a j then 1 else 0
  | ne i j, a => if a i = a j then 0 else 1
  | and φ ψ, a => eval G φ a * eval G ψ a
  | or φ ψ, a => eval G φ a + eval G ψ a
  | ex i φ, a => ∑ᶠ v : G.V, eval G φ (Function.update a i v)
  | all i φ, a => ∏ᶠ v : G.V, eval G φ (Function.update a i v)

/-- The free variables. -/
def freeVars : Formula → Finset ℕ
  | rel i j | eq i j | ne i j => {i, j}
  | and φ ψ | or φ ψ => freeVars φ ∪ freeVars ψ
  | ex i φ | all i φ => (freeVars φ).erase i

/-- All variables occurring in the formula, free or bound. -/
def vars : Formula → Finset ℕ
  | rel i j | eq i j | ne i j => {i, j}
  | and φ ψ | or φ ψ => vars φ ∪ vars ψ
  | ex i φ | all i φ => insert i (vars φ)

/-- The quantifier rank: the largest number of nested quantifiers. -/
def qr : Formula → ℕ
  | rel _ _ | eq _ _ | ne _ _ => 0
  | and φ ψ | or φ ψ => max (qr φ) (qr ψ)
  | ex _ φ | all _ φ => qr φ + 1

/-- A sentence has no free variables. -/
def IsSentence (φ : Formula) : Prop :=
  φ.freeVars = ∅

/-- Existential formulas: no universal quantifier. -/
def IsExistential : Formula → Prop
  | rel _ _ | eq _ _ | ne _ _ => True
  | and φ ψ | or φ ψ => IsExistential φ ∧ IsExistential ψ
  | ex _ φ => IsExistential φ
  | all _ _ => False

/-- Existential positive formulas: no universal quantifier and no
disequality. -/
def IsExistentialPositive : Formula → Prop
  | rel _ _ | eq _ _ => True
  | ne _ _ => False
  | and φ ψ | or φ ψ => IsExistentialPositive φ ∧ IsExistentialPositive ψ
  | ex _ φ => IsExistentialPositive φ
  | all _ _ => False

/-- Primitive positive formulas: built from relational and equality atoms by
conjunction and existential quantification only. -/
def IsPrimitivePositive : Formula → Prop
  | rel _ _ | eq _ _ => True
  | ne _ _ => False
  | and φ ψ => IsPrimitivePositive φ ∧ IsPrimitivePositive ψ
  | or _ _ => False
  | ex _ φ => IsPrimitivePositive φ
  | all _ _ => False

/-- The value `π_G⟦φ⟧ ∈ S` of a sentence `φ` (evaluated at an arbitrary
assignment, on which it does not depend). -/
noncomputable def value {S : Type} [CommSemiring S] (G : SGraph S) (φ : Formula) : S :=
  φ.eval G fun _ => Classical.arbitrary G.V

end Formula

/-- `G ≡^S_𝓛 H`: every sentence of the fragment `𝓛` has the same value in
`G` and in `H`. -/
def LogicallyEquivalent (S : Type) [CommSemiring S] (𝓛 : Formula → Prop)
    (G H : SGraph S) : Prop :=
  ∀ φ : Formula, φ.IsSentence → 𝓛 φ → φ.value G = φ.value H

end Lax382186.FirstOrderLogic
