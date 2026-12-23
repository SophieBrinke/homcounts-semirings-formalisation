import Lax382186.HomomorphismCounts

/-!
---
title: Classes of S-graphs, their images and closure conditions
type: definition
---
A class of $S$-graphs is called an *$S$-class*. For a semiring
homomorphism $h \colon S \to S'$ and an $S$-class $\mathcal C$, the
$S'$-class $h(\mathcal C) = \{h(G) \mid G \in \mathcal C\}$ consists of the
images of the graphs in $\mathcal C$; here $h(G)$ has the vertices of $G$
and the annotation $h \circ \pi_G$.

A class $\mathcal C$ is *closed* under a relation $\sim$ if $G \in \mathcal C$
and $G \sim H$ imply $H \in \mathcal C$.

**Definition 6.3.** Let $h \colon S \to S'$ be a surjective semiring
homomorphism and $\mathcal C$ an $S$-class.
1. $(\mathcal C, h)$ satisfies the *weak closure condition* if
   $h(\mathcal C)$ is closed under $\equiv^{S'}$.
2. $(\mathcal C, h)$ satisfies the *strong closure condition* if
   $\mathcal C$ is closed under the relation $\sim_h$ defined by
   $G \sim_h H \iff h(G) \equiv^{S'} h(H)$.

# Formalization notes

A class is a set of `SGraph S`. The image `h(𝒞)` is the literal image under
`SGraph.map h`. Both closure conditions are defined for every
homomorphism `h`; the results that use them assume surjectivity
explicitly. `≡^{S'}` is `HomEquiv S'` from the Stage 1 package.
-/

namespace Lax190964.GraphClasses

open Lax382186.SGraphs Lax382186.HomomorphismCounts

variable {S S' : Type} [CommSemiring S] [CommSemiring S']

/-- The image `h(𝒞) = {h(G) | G ∈ 𝒞}` of an `S`-class. -/
def image (h : S →+* S') (C : Set (SGraph S)) : Set (SGraph S') :=
  {G' | ∃ G ∈ C, G.map h = G'}

/-- `(𝒞, h)` satisfies the weak closure condition: `h(𝒞)` is closed under
`≡^{S'}`. -/
def WeakClosure (h : S →+* S') (C : Set (SGraph S)) : Prop :=
  ∀ G H : SGraph S', G ∈ image h C → HomEquiv S' G H → H ∈ image h C

/-- `(𝒞, h)` satisfies the strong closure condition: `𝒞` is closed under
`G ∼_h H :⟺ h(G) ≡^{S'} h(H)`. -/
def StrongClosure (h : S →+* S') (C : Set (SGraph S)) : Prop :=
  ∀ G H : SGraph S, G ∈ C → HomEquiv S' (G.map h) (H.map h) → H ∈ C

end Lax190964.GraphClasses
