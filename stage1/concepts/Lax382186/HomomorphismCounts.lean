import Lax382186.SGraphs
import Lax382186.Patterns
import Mathlib.Algebra.BigOperators.Finprod

/-!
---
title: Semiring-weighted homomorphism counts and indistinguishability
type: definition
---
Let $S$ be a commutative semiring, $F$ a pattern graph and $G$ an
$S$-graph. The *$S$-homomorphism count* from $F$ to $G$ is
$$\hom_S(F, G) = \sum_{f \colon V(F) \to V(G)} \; \prod_{uv \in E(F)} \pi_G(f(u), f(v)),$$
where the sum ranges over all maps and the product over the edge multiset
of $F$, both taken in $S$. If $F[\bar a]$ is $L$-labelled and
$\bar b \in V(G)^L$, the *labelled* count
$\hom_S(F[\bar a], G[\bar b])$ is the same sum restricted to the maps $f$
with $f(a_l) = b_l$ for every label $l$.

Two $S$-graphs $G$ and $H$ are *homomorphism indistinguishable* over a
class $\mathcal F$ of pattern graphs if $\hom_S(F, G) = \hom_S(F, H)$ for
all $F \in \mathcal F$. We write $G \equiv^S H$ for the class of all
pattern graphs, $G \equiv^S_{\mathrm{tw}\, k} H$ for the pattern graphs of
treewidth at most $k$, and $G \equiv^S_{\mathrm{td}\, k} H$ for those of
treedepth at most $k$.

# Formalization notes

`∑ᶠ` and `∏ᶠ` are sums and products over finite index types. The class
$\mathcal F$ is given as a predicate on pattern graphs.
-/

namespace Lax382186.HomomorphismCounts

open Lax382186.SGraphs Lax382186.Patterns

variable {S : Type} [CommSemiring S]

/-- The value `∏_{uv ∈ E(F)} π_G(f u, f v)` of a map `f : V(F) → V(G)`. -/
def mapValue (F : Pattern) (G : SGraph S) (f : F.V → G.V) : S :=
  (F.edges.map fun e => G.weight (Sym2.map f e)).prod

/-- The `S`-homomorphism count `hom_S(F, G)`. -/
noncomputable def hom (F : Pattern) (G : SGraph S) : S :=
  ∑ᶠ f : F.V → G.V, mapValue F G f

/-- The labelled `S`-homomorphism count `hom_S(F[ā], G[b̄])`: only maps
sending the vertex labelled `l` to `b l`, for every label `l`, are
counted. -/
noncomputable def homLabelled {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) : S :=
  ∑ᶠ (f : F.V → G.V) (_ : ∀ l, f (F.label l) = b l), mapValue F.toPattern G f

variable (S) in
/-- `G` and `H` are homomorphism indistinguishable over the class of pattern
graphs satisfying `P`. -/
def HomIndistinguishable (P : Pattern → Prop) (G H : SGraph S) : Prop :=
  ∀ F : Pattern, P F → hom F G = hom F H

variable (S) in
/-- `G ≡^S H`: equal `S`-homomorphism counts from all pattern graphs. -/
def HomEquiv (G H : SGraph S) : Prop :=
  HomIndistinguishable S (fun _ => True) G H

variable (S) in
/-- `G ≡^S_{tw k} H`: equal counts from all pattern graphs of treewidth at
most `k`. -/
def HomEquivTw (k : ℕ) (G H : SGraph S) : Prop :=
  HomIndistinguishable S (fun F => F.tw ≤ k) G H

variable (S) in
/-- `G ≡^S_{td k} H`: equal counts from all pattern graphs of treedepth at
most `k`. -/
def HomEquivTd (k : ℕ) (G H : SGraph S) : Prop :=
  HomIndistinguishable S (fun F => F.td ≤ k) G H

end Lax382186.HomomorphismCounts
