import Lax382186.HomomorphismCounts

/-!
---
title: Gluing products multiply labelled homomorphism counts
type: lemma
---
Let $F_1[\bar a]$ and $F_2[\bar a]$ be pattern graphs with the same labels,
$G$ an $S$-graph and $\bar b$ a tuple of vertices of $G$, one for each label.
Then
$$\hom_S(F_1[\bar a], G[\bar b]) \cdot \hom_S(F_2[\bar a], G[\bar b]) = \hom_S((F_1 \cdot F_2)[\bar a], G[\bar b]).$$
This is Lemma 2.6.
-/

namespace Lax382186.GluingProducts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

/-- The labelled count of a gluing product is the product of the labelled
counts. -/
axiom homLabelled_glue {S : Type} [CommSemiring S] {L : Type}
    (F₁ F₂ : LabelledPattern L) (G : SGraph S) (b : L → G.V) :
    homLabelled F₁ G b * homLabelled F₂ G b = homLabelled (F₁.glue F₂) G b

end Lax382186.GluingProducts
