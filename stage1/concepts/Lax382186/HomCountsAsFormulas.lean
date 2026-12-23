import Lax382186.HomomorphismCounts
import Lax382186.FirstOrderLogic

/-!
---
title: Homomorphism counts are primitive positive sentences
type: lemma
---
Let $S$ be a commutative semiring and $F$ a pattern graph.
1. There is a primitive positive sentence $\varphi_F$ with at most
   $\mathrm{tw}(F) + 1$ variables such that
   $\pi_G[\![\varphi_F]\!] = \hom_S(F, G)$ for every $S$-graph $G$
   (Lemma 4.2, computing along a tree decomposition).
2. There is a primitive positive sentence $\psi_F$ of quantifier rank at
   most $\mathrm{td}(F)$ such that $\pi_G[\![\psi_F]\!] = \hom_S(F, G)$ for
   every $S$-graph $G$ (Lemma 4.3, computing along an elimination forest).
-/

namespace Lax382186.HomCountsAsFormulas

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic

/-- Lemma 4.2: a primitive positive sentence with at most `tw(F) + 1`
variables computes `hom_S(F, -)`. -/
axiom exists_pp_vars_le_tw {S : Type} [CommSemiring S] (F : Pattern) :
    ∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.vars.card ≤ F.tw + 1 ∧
      ∀ G : SGraph S, φ.value G = hom F G

/-- Lemma 4.3: a primitive positive sentence of quantifier rank at most
`td(F)` computes `hom_S(F, -)`. -/
axiom exists_pp_qr_le_td {S : Type} [CommSemiring S] (F : Pattern) :
    ∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.qr ≤ F.td ∧
      ∀ G : SGraph S, φ.value G = hom F G

end Lax382186.HomCountsAsFormulas
