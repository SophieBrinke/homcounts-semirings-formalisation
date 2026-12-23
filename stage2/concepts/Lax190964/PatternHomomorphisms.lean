import Lax382186.Patterns

/-!
---
title: Homomorphisms between pattern graphs
type: definition
---
A pattern graph $F$ *maps homomorphically into* a pattern graph $F'$ if
there is a map $g \colon V(F) \to V(F')$ that sends every edge $uv$ of $F$
to an edge $g(u)g(v)$ of $F'$; in particular, loops are sent to loops.
Multiplicities of edges play no role.

# Formalization notes

Edges are elements of the edge multiset `F.edges : Multiset (Sym2 F.V)`;
`Sym2.map g` sends the edge `s(u, v)` to `s(g u, g v)`.
-/

namespace Lax190964.PatternHomomorphisms

open Lax382186.Patterns

/-- `F` maps homomorphically into `F'`. -/
def MapsInto (F F' : Pattern) : Prop :=
  ∃ g : F.V → F'.V, ∀ e ∈ F.edges, Sym2.map g e ∈ F'.edges

end Lax190964.PatternHomomorphisms
