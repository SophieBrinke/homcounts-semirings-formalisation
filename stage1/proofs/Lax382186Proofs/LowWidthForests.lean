import Lax382186.LowWidthForests
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Maps

namespace Lax382186Proofs.LowWidthForests

open Lax382186.Patterns Lax228581.Treewidth Lax183560.TreeDepth Lax183560.AncestorForest
open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-! ### A cycle supplies two adjacent vertices with further neighbours -/

theorem exists_cons {a b : V} (w : G.Walk a b) (h : a ≠ b) :
    ∃ (c : V) (hac : G.Adj a c) (w' : G.Walk c b), w = .cons hac w' := by
  cases w with
  | nil => exact absurd rfl h
  | cons hac w' => exact ⟨_, hac, w', rfl⟩

/-- A graph with a cycle has adjacent vertices `v, x`, a neighbour `y` of `v`
and a neighbour `z` of `x`, and a walk from `z` to `y` avoiding `v` and `x`. -/
theorem cycle_data (hG : ¬ G.IsAcyclic) :
    ∃ (v x z y : V) (r : G.Walk z y), G.Adj v x ∧ G.Adj x z ∧ G.Adj y v ∧
      v ∉ r.support ∧ x ∉ r.support := by
  simp only [IsAcyclic, not_forall, not_not] at hG
  obtain ⟨v, c, hc⟩ := hG
  cases c with
  | nil => exact absurd hc Walk.not_isCycle_nil
  | cons h p =>
    rename_i x
    rw [Walk.cons_isCycle_iff] at hc
    obtain ⟨hp, hedge⟩ := hc
    have hpr : p.reverse.IsPath := hp.reverse
    obtain ⟨y, h2, q, hq⟩ := exists_cons p.reverse h.ne
    rw [hq, Walk.cons_isPath_iff] at hpr
    obtain ⟨hqp, hvq⟩ := hpr
    have hyx : y ≠ x := by
      rintro rfl
      have hq0 : q = .nil := (Walk.isPath_iff_nil.1 hqp).eq_nil
      subst hq0
      apply hedge
      have : p = p.reverse.reverse := by simp
      rw [this, hq, Walk.edges_reverse]
      simp
    obtain ⟨z, h3, r, hr⟩ := exists_cons q.reverse hyx.symm
    have hrs : r.support ⊆ q.support := by
      intro w hw
      have : w ∈ q.reverse.support := by rw [hr]; simp [hw]
      simpa using this
    have hxr : x ∉ r.support := by
      have hqr : q.reverse.IsPath := hqp.reverse
      rw [hr, Walk.cons_isPath_iff] at hqr
      exact hqr.2
    exact ⟨v, x, z, y, r, h, h3, h2.symm, fun hv => hvq (hrs hv), hxr⟩

/-! ### Treewidth at most one -/

section Treewidth

variable (D : TreeDecomposition G)

/-- In a tree, a path lies within the support of every walk with the same
ends. -/
theorem path_support_subset {N : Type} {T : SimpleGraph N} (hT : T.IsAcyclic) {i j : N}
    (p : T.Walk i j) (hp : p.IsPath) (w : T.Walk i j) : p.support ⊆ w.support := by
  classical
  have : p = w.bypass :=
    congrArg Subtype.val ((hT.subsingleton_path i j).elim ⟨p, hp⟩ ⟨w.bypass, w.bypass_isPath⟩)
  rw [this]
  exact w.support_bypass_subset_support

/-- The nodes whose bags contain `v` are convex: they contain every tree
path between two of them. -/
theorem convex {v : V} {i j : D.Node} (hi : v ∈ D.bag i) (hj : v ∈ D.bag j)
    (p : D.tree.Walk i j) (hp : p.IsPath) {n : D.Node} (hn : n ∈ p.support) :
    v ∈ D.bag n := by
  obtain ⟨w⟩ := (D.bag_indices_connected v).preconnected ⟨i, hi⟩ ⟨j, hj⟩
  have hn' := path_support_subset D.isTree.isAcyclic p hp
    (w.map (Embedding.induce {i | v ∈ D.bag i}).toHom) hn
  erw [Walk.support_map, List.mem_map] at hn'
  obtain ⟨m, -, rfl⟩ := hn'
  exact m.2

/-- Tree paths between bags of the ends of a graph walk only meet bags
containing a vertex of the walk. -/
theorem walk_lift {y z : V} (W : G.Walk y z) :
    ∀ {i j : D.Node}, y ∈ D.bag i → z ∈ D.bag j → ∀ (P : D.tree.Walk i j), P.IsPath →
      ∀ n ∈ P.support, ∃ w ∈ W.support, w ∈ D.bag n := by
  induction W with
  | nil => exact fun hi hj P hP n hn => ⟨_, Walk.start_mem_support _, convex D hi hj P hP hn⟩
  | @cons y y' z h W' ih =>
    intro i j hi hj P hP n hn
    classical
    obtain ⟨k, hk1, hk2⟩ := D.edge_mem_bag h
    obtain ⟨w1⟩ := D.isTree.connected.preconnected i k
    obtain ⟨w2⟩ := D.isTree.connected.preconnected k j
    have hn' := path_support_subset D.isTree.isAcyclic P hP (w1.bypass.append w2.bypass) hn
    rcases (Walk.mem_support_append_iff _ _).1 hn' with h1 | h2
    · exact ⟨y, Walk.start_mem_support _, convex D hi hk1 _ w1.bypass_isPath h1⟩
    · obtain ⟨w, hw, hwn⟩ := ih hk2 hj _ w2.bypass_isPath n h2
      exact ⟨w, by simp [hw], hwn⟩

/-- If a tree walk from a bag of `t` to a bag of `s` only meets bags of `s`
or `t`, and some bag contains both, then the walk meets a bag containing
both. -/
theorem switch (s t : V) (c : D.Node) (hcs : s ∈ D.bag c) (hct : t ∈ D.bag c) :
    ∀ {a b : D.Node} (q : D.tree.Walk a b), (∀ n ∈ q.support, s ∈ D.bag n ∨ t ∈ D.bag n) →
      t ∈ D.bag a → s ∈ D.bag b → ∃ n ∈ q.support, s ∈ D.bag n ∧ t ∈ D.bag n := by
  intro a b q
  induction q with
  | nil => exact fun _ ha hb => ⟨_, Walk.start_mem_support _, hb, ha⟩
  | @cons a a' b h q' ih =>
    intro hall ha hb
    by_cases hsa : s ∈ D.bag a
    · exact ⟨a, Walk.start_mem_support _, hsa, ha⟩
    by_cases hta' : t ∈ D.bag a'
    · obtain ⟨n, hn, hn'⟩ := ih (fun n hn => hall n (by simp [hn])) hta' hb
      exact ⟨n, by simp [hn], hn'⟩
    exfalso
    classical
    have hsa' : s ∈ D.bag a' :=
      (hall a' (by simp [Walk.start_mem_support])).resolve_right hta'
    obtain ⟨w⟩ := D.isTree.connected.preconnected c a
    by_cases hmem : a' ∈ w.bypass.support
    · exact hta' (convex D hct ha _ w.bypass_isPath hmem)
    · have hpath := w.bypass_isPath.concat hmem h
      exact hsa (convex D hcs hsa' _ hpath (by simp [Walk.support_concat]))

/-- A graph with a tree decomposition of bags of size at most two is a
forest. -/
theorem isAcyclic_of_bags (hD : ∀ i, (D.bag i).card ≤ 2) : G.IsAcyclic := by
  classical
  by_contra hG
  obtain ⟨v, x, z, y, r, hvx, hxz, hyv, hvr, hxr⟩ := cycle_data hG
  obtain ⟨c, hc1, hc2⟩ := D.edge_mem_bag hvx
  obtain ⟨a, ha1, ha2⟩ := D.edge_mem_bag hxz
  obtain ⟨b, hb1, hb2⟩ := D.edge_mem_bag hyv
  obtain ⟨w1⟩ := D.isTree.connected.preconnected a c
  obtain ⟨w2⟩ := D.isTree.connected.preconnected c b
  let q := (w1.bypass.append w2.bypass).bypass
  have hall : ∀ n ∈ q.support, v ∈ D.bag n ∨ x ∈ D.bag n := by
    intro n hn
    rcases (Walk.mem_support_append_iff _ _).1 (Walk.support_bypass_subset_support _ hn) with h1 | h2
    · exact Or.inr (convex D ha1 hc2 _ w1.bypass_isPath h1)
    · exact Or.inl (convex D hc1 hb2 _ w2.bypass_isPath h2)
  obtain ⟨n, hn, hvn, hxn⟩ := switch D v x c hc1 hc2 q hall ha1 hb2
  obtain ⟨w, hw, hwn⟩ := walk_lift D r ha2 hb1 q (Walk.bypass_isPath _) n hn
  have hwv : w ≠ v := fun h => hvr (h ▸ hw)
  have hwx : w ≠ x := fun h => hxr (h ▸ hw)
  have hsub : ({v, x, w} : Finset V) ⊆ D.bag n := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  have hcard : ({v, x, w} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hwx.symm]
    simp [hvx.ne, hwv.symm]
  have := (Finset.card_le_card hsub).trans (hD n)
  omega

/-- Every finite graph has a tree decomposition (one node, one bag). -/
theorem exists_hasTreewidthAtMost [Finite V] (G : SimpleGraph V) :
    ∃ w, HasTreewidthAtMost G w := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V,
    ⟨{ Node := Unit, tree := ⊥, isTree := ⟨?_, isAcyclic_bot⟩,
       bag := fun _ => Finset.univ, vertex_mem_bag := fun _ => ⟨(), Finset.mem_univ _⟩,
       edge_mem_bag := fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩,
       bag_indices_connected := fun v => ?_ }, fun _ => ?_⟩⟩
  · exact (connected_iff _).2 ⟨Preconnected.of_subsingleton, ⟨()⟩⟩
  · haveI : Nonempty {i : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ _⟩⟩
    exact (connected_iff _).2 ⟨Preconnected.of_subsingleton, inferInstance⟩
  · simp

end Treewidth

/-! ### Treedepth at most two -/

section Treedepth

/-- Every finite graph lies in the closure of a path (a linear order). -/
theorem exists_hasTreedepthAtMost [Finite V] (G : SimpleGraph V) :
    ∃ k, HasTreedepthAtMost G k := by
  have := Fintype.ofFinite V
  let e := Fintype.equivFin V
  refine ⟨Fintype.card V,
    ⟨{ ancestor := fun u v => e u < e v, transitive := ⟨fun _ _ _ => lt_trans⟩,
       irreflexive := ⟨fun _ => lt_irrefl _⟩,
       ancestors_linearly_ordered := fun u v _ _ => ?_ }, fun u v huv => ?_, e,
      fun _ _ h => h⟩⟩
  · rcases lt_trichotomy (e u) (e v) with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl (e.injective h)
    · exact Or.inr (Or.inr h)
  · rcases lt_trichotomy (e u) (e v) with h | h | h
    · exact Or.inl h
    · exact absurd (e.injective h) huv.ne
    · exact Or.inr h

/-- A graph in the closure of a forest of height at most two is a forest
(a star forest): a vertex of rank one has at most one neighbour. -/
theorem isAcyclic_of_hasTreedepthAtMost {k : ℕ} (hk : k ≤ 2) (h : HasTreedepthAtMost G k) :
    G.IsAcyclic := by
  obtain ⟨Fo, hcl, rank, hrank⟩ := h
  have hlt : ∀ u, (rank u : ℕ) < 2 := fun u => lt_of_lt_of_le (rank u).2 hk
  have hanc : ∀ ⦃u w⦄, Fo.ancestor u w → (rank u : ℕ) < rank w := fun u w h => hrank h
  have hne : ∀ ⦃u w⦄, G.Adj u w → (rank u : ℕ) ≠ rank w := by
    intro u w huw heq
    rcases hcl huw with h | h
    · exact absurd (hanc h) (by omega)
    · exact absurd (hanc h) (by omega)
  -- a vertex of rank one has at most one neighbour
  have hstar : ∀ ⦃w a b⦄, G.Adj a w → G.Adj b w → (rank w : ℕ) = 1 → a = b := by
    intro w a b ha hb hw
    have hA : ∀ ⦃u⦄, G.Adj u w → Fo.ancestor u w := by
      intro u hu
      rcases hcl hu with h | h
      · exact h
      · exact absurd (hanc h) (by have := hlt u; omega)
    rcases Fo.ancestors_linearly_ordered a b w ⟨hA ha, hA hb⟩ with h | h | h
    · exact h
    · have h1 := hanc h; have h2 := hanc (hA hb); omega
    · have h1 := hanc h; have h2 := hanc (hA ha); omega
  by_contra hG
  obtain ⟨v, x, z, y, r, hvx, hxz, hyv, hvr, hxr⟩ := cycle_data hG
  have hrv := hlt v
  have hrx := hlt x
  have hvxr := hne hvx
  by_cases hv : (rank v : ℕ) = 1
  · -- `v` has the distinct neighbours `x` and `y`
    exact hxr (hstar hvx.symm hyv hv ▸ Walk.end_mem_support r)
  · -- `x` has rank one and the distinct neighbours `v` and `z`
    have hx : (rank x : ℕ) = 1 := by omega
    exact hvr (hstar hvx hxz.symm hx ▸ Walk.start_mem_support r)

end Treedepth

/--
---
conclusion: Lax382186.LowWidthForests.isAcyclic_of_tw_le_one_or_td_le_two
---
A cycle gives a node whose bag contains three of its vertices: the bags of two
adjacent cycle vertices and the bags meeting the rest of the cycle are
pairwise intersecting subtrees, so (Helly property in trees) some bag meets
all three. With treedepth at most two, every vertex of rank one has at most
one neighbour, while every cycle has such a vertex with two neighbours.
-/
theorem isAcyclic_of_tw_le_one_or_td_le_two (F : Pattern) (h : F.tw ≤ 1 ∨ F.td ≤ 2) :
    F.underlying.IsAcyclic := by
  rcases h with h | h
  · have h' : sInf {w | HasTreewidthAtMost F.underlying w} ≤ 1 := h
    obtain ⟨D, hD⟩ := Nat.sInf_mem (exists_hasTreewidthAtMost F.underlying)
    exact isAcyclic_of_bags D fun i => (hD i).trans (Nat.add_le_add_right h' 1)
  · have h' : sInf {k | HasTreedepthAtMost F.underlying k} ≤ 2 := h
    exact isAcyclic_of_hasTreedepthAtMost h'
      (Nat.sInf_mem (exists_hasTreedepthAtMost F.underlying))

end Lax382186Proofs.LowWidthForests
