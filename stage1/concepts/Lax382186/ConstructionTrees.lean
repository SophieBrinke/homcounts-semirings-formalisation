import Lax382186.Patterns
import Mathlib.Data.Fintype.Card

/-!
---
title: Construction trees and the classes T^k_q
type: definition
---
Let $k \in \mathbb N$. A *$k$-construction tree* for a (possibly labelled)
pattern graph $F$ is a rooted tree $T$ whose nodes $t$ carry labelled
pattern graphs $\lambda(t)$ with at most $k$ labels, such that
1. the root carries $F$,
2. every leaf carries a pattern graph in which every vertex has a label,
3. every node with exactly one child $t'$ is an *elimination node*:
   $\lambda(t)$ is obtained from $\lambda(t')$ by removing one label, and
4. every node with children $u_1, \dots, u_m$, $m \geq 2$, is a *product
   node*: $\lambda(t) = \lambda(u_1) \cdots \lambda(u_m)$ is the gluing
   product of its children. The children may carry different sets of
   labels; vertices carrying the same label are identified.

The *elimination depth* of the tree is the largest number of elimination
nodes on a path from the root to a leaf. A pattern graph is
*$(k,q)$-constructible* if it has a $k$-construction tree of elimination
depth at most $q$. The class $\mathcal T^k_q$ consists of the
$(k,q)$-constructible pattern graphs. (It coincides with the class of
pattern graphs that admit a $k$-pebble forest cover of depth at most $q$,
by a theorem of Adler, Fluck, Seppelt and Spitzer; that description is not
used here.)

# Formalization notes

Constructibility is the least predicate closed under the three kinds of
nodes, read from the leaves upwards. A gluing product of $m$ graphs is a
repeated binary gluing product. The binary gluing product `glue` is
defined for two pattern graphs with the same label set; a product of
pattern graphs with label sets $L_1, L_2$ is the gluing product of both,
each first *extended* to $L_1 \cup L_2$ by adding, for the missing labels,
fresh isolated vertices carrying them. Such an extension is itself a
product with a leaf of isolated labelled vertices, so it is a rule of its
own (`extend`); it also renames labels along an injective map, as label
names do not matter. A label set is a type `L`; removing one
label turns a pattern labelled by `Option L` (the labels of `L` and one
further label `none`) into a pattern labelled by `L`. Since gluing products
are only defined up to the choice of vertices, constructibility is also
closed under isomorphism. An unlabelled pattern graph is the labelled
pattern graph with the empty set of labels (`Pattern.unlabelled`).
-/

namespace Lax382186.ConstructionTrees

open Lax382186.Patterns

/-- `Constructible k q F`: the `L`-labelled pattern graph `F` has a
`k`-construction tree of elimination depth at most `q`. -/
inductive Constructible (k : ℕ) : ℕ → {L : Type} → LabelledPattern L → Prop
  /-- A leaf: at most `k` labels, and every vertex carries a label. -/
  | leaf {q : ℕ} {L : Type} [Fintype L] (F : LabelledPattern L)
      (card_le : Fintype.card L ≤ k) (surj : Function.Surjective F.label) :
      Constructible k q F
  /-- A product node: the gluing product of two constructible pattern graphs
  with the same labels. -/
  | glue {q : ℕ} {L : Type} {F₁ F₂ : LabelledPattern L} :
      Constructible k q F₁ → Constructible k q F₂ → Constructible k q (F₁.glue F₂)
  /-- An elimination node: one label is removed, and the elimination depth
  grows by one. -/
  | forget {q : ℕ} {L : Type} {F : LabelledPattern (Option L)} :
      Constructible k q F → Constructible k (q + 1) F.forget
  /-- An extension (a product with a leaf of isolated labelled vertices,
  possibly renaming labels): `F'` arises from `F` by renaming the labels
  along the injective map `e` and adding fresh isolated vertices that carry
  exactly the new labels, of which there may be at most `k` in total. -/
  | extend {q : ℕ} {L L' : Type} [Fintype L'] {F : LabelledPattern L}
      (F' : LabelledPattern L') (e : L → L') (j : F.V → F'.V)
      (card_le : Fintype.card L' ≤ k) (he : Function.Injective e)
      (hj : Function.Injective j)
      (edges_eq : F'.edges = F.edges.map (Sym2.map j))
      (label_comp : ∀ l, F'.label (e l) = j (F.label l))
      (new_labelled : ∀ v, v ∉ Set.range j → ∃ l, l ∉ Set.range e ∧ F'.label l = v)
      (new_fresh : ∀ l, l ∉ Set.range e → F'.label l ∉ Set.range j) :
      Constructible k q F → Constructible k q F'
  /-- Constructibility does not depend on the names of the vertices. -/
  | iso {q : ℕ} {L : Type} {F F' : LabelledPattern L} :
      F.Isomorphic F' → Constructible k q F → Constructible k q F'

/-- The class `T^k_q` of `(k, q)`-constructible (unlabelled) pattern
graphs. -/
def InT (k q : ℕ) (F : Pattern) : Prop :=
  Constructible k q F.unlabelled

end Lax382186.ConstructionTrees
