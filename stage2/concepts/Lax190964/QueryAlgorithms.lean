import Lax190964.GraphClasses
import Lax382186.Patterns

/-!
---
title: Homomorphism query algorithms and their preservation
type: definition
---
For a tuple $\mathcal F = (F_1, \dots, F_k)$ of pattern graphs and an
$S$-graph $G$, $\hom_S(\mathcal F, G) = (\hom_S(F_1, G), \dots,
\hom_S(F_k, G)) \in S^k$.

**Definition 6.1 (Query algorithms).** Let $S$ be a semiring, $\mathcal C$
an $S$-class and $k > 0$. An *$S$-query algorithm for $\mathcal C$* is a pair
$(\mathcal F, X)$, where $\mathcal F = (F_1, \dots, F_k)$ is a tuple of
connected pattern graphs and $X \subseteq S^k$, such that for all $S$-graphs
$G$: $G \in \mathcal C$ if, and only if, $\hom_S(\mathcal F, G) \in X$. We
also say that $(\mathcal F, X)$ *recognises* $\mathcal C$; every pair
$(\mathcal F, X)$ recognises exactly one class. The algorithm is *reduced*
if for every $\bar t \in X$ there is an $S$-graph $G$ with
$\hom_S(\mathcal F, G) = \bar t$.

For a semiring homomorphism $h \colon S \to S'$, $h(X) = \{h(\bar t) \mid
\bar t \in X\} \subseteq S'^k$, where $h$ is applied entrywise, and
$(\mathcal F, h(X))$ is an $S'$-query algorithm.

**Definition 6.2 (Preservation).** Let $h \colon S \to S'$ be a surjective
semiring homomorphism and $\mathcal A = (\mathcal F, X)$ a reduced $S$-query
algorithm for an $S$-class $\mathcal C$. Then $h$ *preserves* $\mathcal A$
if the $S'$-query algorithm $(\mathcal F, h(X))$ recognises the $S'$-class
$h(\mathcal C)$.

# Formalization notes

A query algorithm is a structure bundling $k > 0$, the patterns indexed by
`Fin k`, their connectedness, and $X$. `A.Class` is the class it
recognises, so "`A` is a query algorithm for `𝒞`" is `A.Recognises 𝒞`,
which says `𝒞 = A.Class`. Preservation is defined for every `h` and every
query algorithm, with `𝒞 = A.Class`; the results assume surjectivity and
reducedness explicitly.
-/

namespace Lax190964.QueryAlgorithms

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.GraphClasses

/-- An `S`-query algorithm `(𝓕, X)` with `k > 0` connected patterns. -/
structure QueryAlgorithm (S : Type) [CommSemiring S] where
  /-- The number of patterns. -/
  k : ℕ
  /-- There is at least one pattern. -/
  pos : 0 < k
  /-- The patterns `F₁, …, F_k`. -/
  F : Fin k → Pattern
  /-- Every pattern is connected. -/
  connected : ∀ i, (F i).Connected
  /-- The accepted tuples of homomorphism counts. -/
  X : Set (Fin k → S)

namespace QueryAlgorithm

variable {S S' : Type} [CommSemiring S] [CommSemiring S']

/-- `hom_S(𝓕, G) = (hom_S(F₁, G), …, hom_S(F_k, G))`. -/
noncomputable def counts (A : QueryAlgorithm S) (G : SGraph S) : Fin A.k → S :=
  fun i => hom (A.F i) G

/-- The class recognised by `A`: all `G` with `hom_S(𝓕, G) ∈ X`. -/
def Class (A : QueryAlgorithm S) : Set (SGraph S) :=
  {G | A.counts G ∈ A.X}

/-- `A` is a query algorithm for `𝒞`: `G ∈ 𝒞 ⟺ hom_S(𝓕, G) ∈ X`. -/
def Recognises (A : QueryAlgorithm S) (C : Set (SGraph S)) : Prop :=
  ∀ G : SGraph S, G ∈ C ↔ A.counts G ∈ A.X

/-- `A` is reduced: every tuple in `X` is realised by some `S`-graph. -/
def Reduced (A : QueryAlgorithm S) : Prop :=
  ∀ t ∈ A.X, ∃ G : SGraph S, A.counts G = t

/-- The `S'`-query algorithm `(𝓕, h(X))`. -/
def map (h : S →+* S') (A : QueryAlgorithm S) : QueryAlgorithm S' where
  k := A.k
  pos := A.pos
  F := A.F
  connected := A.connected
  X := (fun t => h ∘ t) '' A.X

/-- `h` preserves `A`: `(𝓕, h(X))` recognises `h(𝒞)`, where `𝒞` is the
class recognised by `A`. -/
def Preserves (h : S →+* S') (A : QueryAlgorithm S) : Prop :=
  (A.map h).Recognises (image h A.Class)

end QueryAlgorithm

end Lax190964.QueryAlgorithms
