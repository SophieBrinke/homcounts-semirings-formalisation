import Lax382186.CountingLogic
import Lax382186.FirstOrderLogic

/-!
---
title: Counting logic and first-order logic with natural-number semantics
type: proposition
---
Let $G$ and $H$ be $\mathbb N$-graphs whose annotations all lie in
$\{0, 1\}$. For all $k, q \in \mathbb N$,
$$G \equiv_{\mathcal C^k} H \iff G \equiv^{\mathbb N}_{\mathrm{FO}^k} H
\qquad\text{and}\qquad
G \equiv_{\mathcal C_q} H \iff G \equiv^{\mathbb N}_{\mathrm{FO}_q} H.$$
This is Proposition 2.3 (Brinke 2023, Proposition 4.12). On the left,
$G$ and $H$ are read as classical graphs.
-/

namespace Lax382186.CountingLogicComparison

open Lax382186.SGraphs Lax382186.CountingLogic Lax382186.FirstOrderLogic

/-- On `{0,1}`-annotated `ℕ`-graphs, `C^k`-equivalence is `FO^k`-equivalence
with `ℕ`-semantics, and `C_q`-equivalence is `FO_q`-equivalence with
`ℕ`-semantics. -/
axiom counting_iff_nat (G H : SGraph ℕ) (hG : ∀ u v, G.π u v ≤ 1)
    (hH : ∀ u v, H.π u v ≤ 1) :
    (∀ k : ℕ, CEquivalent (fun φ => φ.vars.card ≤ k) G H ↔
      LogicallyEquivalent ℕ (fun φ => φ.vars.card ≤ k) G H) ∧
    (∀ q : ℕ, CEquivalent (fun φ => φ.qr ≤ q) G H ↔
      LogicallyEquivalent ℕ (fun φ => φ.qr ≤ q) G H)

end Lax382186.CountingLogicComparison
