import Lax382186.ConnectedPatterns
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Prod
import Mathlib.SetTheory.Cardinal.NatCard

namespace Lax382186Proofs.ConnectedPatterns

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

/-! ### Monotonicity of treewidth and treedepth under injective homomorphisms -/

section Monotone

open Lax228581.Treewidth Lax183560.TreeDepth Lax183560.AncestorForest

variable {V W : Type}

/-- Every finite graph has a tree decomposition (one node, one bag). -/
theorem exists_hasTreewidthAtMost [Finite V] (G : SimpleGraph V) :
    ∃ w, HasTreewidthAtMost G w := by
  classical
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V,
    ⟨{ Node := Unit, tree := ⊥, isTree := ⟨?_, SimpleGraph.isAcyclic_bot⟩,
       bag := fun _ => Finset.univ, vertex_mem_bag := fun _ => ⟨(), Finset.mem_univ _⟩,
       edge_mem_bag := fun _ _ _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩,
       bag_indices_connected := fun v => ?_ }, fun _ => ?_⟩⟩
  · exact (SimpleGraph.connected_iff _).2 ⟨SimpleGraph.Preconnected.of_subsingleton, ⟨()⟩⟩
  · haveI : Nonempty {i : Unit | v ∈ (Finset.univ : Finset V)} := ⟨⟨(), Finset.mem_univ _⟩⟩
    exact (SimpleGraph.connected_iff _).2 ⟨SimpleGraph.Preconnected.of_subsingleton, inferInstance⟩
  · simp

/-- Tree decompositions pull back along injective homomorphisms. -/
theorem hasTW_comap [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    {w : ℕ} (h : HasTreewidthAtMost G w) : HasTreewidthAtMost H w := by
  classical
  obtain ⟨D, hD⟩ := h
  have hmem : ∀ (a : W) i, a ∈ Finset.univ.filter (fun a => f a ∈ D.bag i) ↔ f a ∈ D.bag i :=
    fun a i => by simp
  refine ⟨{ Node := D.Node, nodeFintype := D.nodeFintype, tree := D.tree, isTree := D.isTree,
            bag := fun i => Finset.univ.filter (fun a => f a ∈ D.bag i),
            vertex_mem_bag := fun a => ?_, edge_mem_bag := fun a b hab => ?_,
            bag_indices_connected := fun a => ?_ }, fun i => ?_⟩
  · obtain ⟨i, hi⟩ := D.vertex_mem_bag (f a)
    exact ⟨i, (hmem a i).2 hi⟩
  · obtain ⟨i, hi, hi'⟩ := D.edge_mem_bag (hadj a b hab)
    exact ⟨i, (hmem a i).2 hi, (hmem b i).2 hi'⟩
  · have : {i | a ∈ Finset.univ.filter (fun a => f a ∈ D.bag i)} = {i | f a ∈ D.bag i} :=
      Set.ext fun i => hmem a i
    rw [this]
    exact D.bag_indices_connected (f a)
  · refine le_trans ?_ (hD i)
    exact Finset.card_le_card_of_injOn f (fun a ha => by simpa using ha) hf.injOn

/-- Treewidth does not increase along injective homomorphisms. -/
theorem treewidth_le_of_inj [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) :
    sInf {w | HasTreewidthAtMost H w} ≤ sInf {w | HasTreewidthAtMost G w} := by
  have := Fintype.ofFinite W
  exact Nat.sInf_le (hasTW_comap f hf hadj (Nat.sInf_mem (exists_hasTreewidthAtMost G)))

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

/-- Elimination forests pull back along injective homomorphisms. -/
theorem hasTD_comap {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b))
    {k : ℕ} (h : HasTreedepthAtMost G k) : HasTreedepthAtMost H k := by
  obtain ⟨Fo, hcl, rank, hrank⟩ := h
  refine ⟨{ ancestor := fun a b => Fo.ancestor (f a) (f b),
            transitive := ⟨fun a b c h₁ h₂ => Fo.transitive.trans _ _ _ h₁ h₂⟩,
            irreflexive := ⟨fun a => Fo.irreflexive.irrefl (f a)⟩,
            ancestors_linearly_ordered := fun u v w huvw => ?_ },
          fun a b hab => hcl (hadj a b hab), rank ∘ f, fun a b hab => hrank hab⟩
  rcases Fo.ancestors_linearly_ordered (f u) (f v) (f w) huvw with h | h | h
  · exact Or.inl (hf h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Treedepth does not increase along injective homomorphisms. -/
theorem treedepth_le_of_inj [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ a b, H.Adj a b → G.Adj (f a) (f b)) :
    sInf {k | HasTreedepthAtMost H k} ≤ sInf {k | HasTreedepthAtMost G k} :=
  Nat.sInf_le (hasTD_comap f hf hadj (Nat.sInf_mem (exists_hasTreedepthAtMost G)))

end Monotone

/-! ### Restricting a pattern graph to a set of vertices -/

section Restrict

variable (F : Pattern) (p : F.V → Prop)

open Classical in
/-- A retraction of `V(F)` onto `{v // p v}`. -/
noncomputable def retr (x : {v // p v}) (v : F.V) : {v // p v} :=
  if h : p v then ⟨v, h⟩ else x

open Classical in
/-- The sub-pattern on the vertices satisfying `p`, with the edges both of
whose endpoints satisfy `p`. -/
noncomputable def restrict (x : {v // p v}) : Pattern where
  V := {v // p v}
  nonempty := ⟨x⟩
  edges := (F.edges.filter (fun e => ∀ v ∈ e, p v)).map (Sym2.map (retr F p x))

variable {F p}

theorem map_val_retr (x : {v // p v}) (e : Sym2 F.V) (he : ∀ v ∈ e, p v) :
    Sym2.map Subtype.val (Sym2.map (retr F p x) e) = e := by
  induction e using Sym2.ind with
  | _ a b =>
    have ha := he a (Sym2.mem_mk_left a b)
    have hb := he b (Sym2.mem_mk_right a b)
    simp [retr, ha, hb]

/-- The underlying simple graph of the restriction maps into that of `F`. -/
theorem restrict_adj (x : {v // p v}) (a b : {v // p v})
    (h : (restrict F p x).underlying.Adj a b) : F.underlying.Adj a.1 b.1 := by
  classical
  have key : ∀ a b : {v // p v}, s(a, b) ∈ (restrict F p x).edges → s(a.1, b.1) ∈ F.edges := by
    intro a b hab
    obtain ⟨e, he', hee⟩ := Multiset.mem_map.1 hab
    obtain ⟨he, hp⟩ := Multiset.mem_filter.1 he'
    have := congrArg (Sym2.map Subtype.val) hee
    rw [map_val_retr x e hp] at this
    simpa [this] using he
  simp only [Pattern.underlying, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨fun hab => h.1 (Subtype.ext hab), h.2.imp (key a b) (key b a)⟩

variable {S : Type} [CommSemiring S]

open Classical in
theorem mapValue_restrict (x : {v // p v}) (G : SGraph S) (f : F.V → G.V) :
    mapValue (restrict F p x) G (fun y => f y.1) =
      ((F.edges.filter (fun e => ∀ v ∈ e, p v)).map fun e => G.weight (Sym2.map f e)).prod := by
  unfold mapValue
  simp only [restrict, Multiset.map_map]
  congr 1
  refine Multiset.map_congr (by congr) fun e he => ?_
  rw [Multiset.mem_filter] at he
  conv_rhs => rw [← map_val_retr x e he.2]
  simp only [Function.comp_apply, Sym2.map_map]

/-- If every edge lies inside `p` or inside its complement, the count
factorises. -/
theorem hom_split (hsep : ∀ e ∈ F.edges, (∀ v ∈ e, p v) ∨ (∀ v ∈ e, ¬ p v))
    (x : {v // p v}) (y : {v // ¬ p v}) (G : SGraph S) :
    hom F G = hom (restrict F p x) G * hom (restrict F (fun v => ¬ p v) y) G := by
  classical
  have hval : ∀ f : F.V → G.V, mapValue F G f =
      mapValue (restrict F p x) G (fun z => f z.1) *
        mapValue (restrict F (fun v => ¬ p v) y) G (fun z => f z.1) := by
    intro f
    rw [mapValue_restrict, mapValue_restrict, ← Multiset.prod_add, ← Multiset.map_add]
    unfold mapValue
    congr 2
    conv_lhs => rw [← Multiset.filter_add_not (fun e => ∀ v ∈ e, p v) F.edges]
    congr 1
    refine Multiset.filter_congr fun e he => ?_
    rcases hsep e he with h | h
    · have hn : ¬ ∀ v ∈ e, ¬ p v := by
        induction e using Sym2.ind with
        | _ a b => exact fun hall => hall a (Sym2.mem_mk_left a b) (h a (Sym2.mem_mk_left a b))
      exact ⟨fun hc => absurd h hc, fun hc => absurd hc hn⟩
    · refine ⟨fun _ => h, fun _ hall => ?_⟩
      induction e using Sym2.ind with
      | _ a b => exact h a (Sym2.mem_mk_left a b) (hall a (Sym2.mem_mk_left a b))
  unfold hom
  letI := Fintype.ofFinite F.V
  letI := Fintype.ofFinite G.V
  letI : Fintype (restrict F p x).V := Fintype.ofFinite _
  letI : Fintype (restrict F (fun v => ¬ p v) y).V := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (F.V → G.V) ≃ ((restrict F p x).V → G.V) × ((restrict F (fun v => ¬ p v) y).V → G.V) :=
    Equiv.piEquivPiSubtypeProd p (fun _ => G.V)
  refine Fintype.sum_equiv e _ _ fun f => ?_
  rw [hval]
  rfl

end Restrict

/-- Restricting does not increase treewidth. -/
theorem tw_restrict {F : Pattern} {p : F.V → Prop} (x : {v // p v}) :
    (restrict F p x).tw ≤ F.tw := by
  unfold Pattern.tw Lax228581.Treewidth.treewidth
  exact treewidth_le_of_inj Subtype.val Subtype.val_injective (restrict_adj x)

/-- Restricting does not increase treedepth. -/
theorem td_restrict {F : Pattern} {p : F.V → Prop} (x : {v // p v}) :
    (restrict F p x).td ≤ F.td := by
  unfold Pattern.td Lax183560.TreeDepth.treedepth
  exact treedepth_le_of_inj Subtype.val Subtype.val_injective (restrict_adj x)

variable {S : Type} [CommSemiring S]

/-- Core induction: for a property `Q` of patterns preserved under
restriction, a distinguishing pattern with `Q` yields a connected one. -/
theorem exists_connected_of (Q : Pattern → Prop)
    (hQ : ∀ (F : Pattern) (p : F.V → Prop) (x : {v // p v}), Q F → Q (restrict F p x))
    (G H : SGraph S) :
    ∀ (n : ℕ) (F : Pattern), Nat.card F.V = n → Q F → hom F G ≠ hom F H →
      ∃ F' : Pattern, F'.Connected ∧ Q F' ∧ hom F' G ≠ hom F' H := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro F hn hQF hF
  by_cases hc : F.Connected
  · exact ⟨F, hc, hQF, hF⟩
  have hpre : ¬ F.underlying.Preconnected := fun h =>
    hc ((SimpleGraph.connected_iff _).2 ⟨h, inferInstance⟩)
  simp only [SimpleGraph.Preconnected, not_forall] at hpre
  obtain ⟨u, v, huv⟩ := hpre
  let p : F.V → Prop := fun w => F.underlying.Reachable u w
  have hsep : ∀ e ∈ F.edges, (∀ w ∈ e, p w) ∨ (∀ w ∈ e, ¬ p w) := by
    intro e he
    induction e using Sym2.ind with
    | _ a b =>
      have hab : p a ↔ p b := by
        by_cases h : a = b
        · subst h; rfl
        · have hadj : F.underlying.Adj a b := by
            simp only [Pattern.underlying, SimpleGraph.fromRel_adj]
            exact ⟨h, Or.inl he⟩
          exact ⟨fun hr => hr.trans hadj.reachable, fun hr => hr.trans hadj.reachable.symm⟩
      by_cases ha : p a
      · left
        intro w hw
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact ha
        · exact hab.1 ha
      · right
        intro w hw
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact ha
        · exact fun hb => ha (hab.2 hb)
  let x : {w // p w} := ⟨u, SimpleGraph.Reachable.refl u⟩
  let y : {w // ¬ p w} := ⟨v, huv⟩
  have h1 : Nat.card (restrict F p x).V < n :=
    hn ▸ Finite.card_subtype_lt (p := p) (x := v) huv
  have h2 : Nat.card (restrict F (fun w => ¬ p w) y).V < n :=
    hn ▸ Finite.card_subtype_lt (p := fun w => ¬ p w) (x := u) (not_not.2 x.2)
  rw [hom_split hsep x y G, hom_split hsep x y H] at hF
  by_cases hd : hom (restrict F p x) G = hom (restrict F p x) H
  · rw [hd] at hF
    have hd2 : hom (restrict F (fun w => ¬ p w) y) G ≠ hom (restrict F (fun w => ¬ p w) y) H :=
      fun h => hF (by rw [h])
    exact ih _ h2 _ rfl (hQ F _ y hQF) hd2
  · exact ih _ h1 _ rfl (hQ F p x hQF) hd

/--
---
conclusion: Lax382186.ConnectedPatterns.exists_connected
---
By strong induction on the number of vertices: a disconnected pattern splits
into a connected component and the rest, and its count is the product of
their counts (proved directly, by splitting the maps and the edge
multiset), so one of the two smaller parts already distinguishes `G` and
`H`.
-/
theorem exists_connected (G H : SGraph S) (h : ¬ HomEquiv S G H) :
    ∃ F : Pattern, F.Connected ∧ hom F G ≠ hom F H := by
  simp only [HomEquiv, HomIndistinguishable, not_forall] at h
  obtain ⟨F, -, hF⟩ := h
  obtain ⟨F', hc, -, hF'⟩ :=
    exists_connected_of (fun _ => True) (fun _ _ _ _ => trivial) G H _ F rfl trivial hF
  exact ⟨F', hc, hF'⟩

/--
---
conclusion: Lax382186.ConnectedPatterns.exists_connected_tw
---
As for `exists_connected`; the parts are induced sub-patterns, whose
underlying simple graphs embed into that of the pattern, and tree
decompositions pull back along such embeddings, so treewidth does not grow.
-/
theorem exists_connected_tw (k : ℕ) (G H : SGraph S) (h : ¬ HomEquivTw S k G H) :
    ∃ F : Pattern, F.Connected ∧ F.tw ≤ k ∧ hom F G ≠ hom F H := by
  simp only [HomEquivTw, HomIndistinguishable, not_forall] at h
  obtain ⟨F, hk, hF⟩ := h
  exact exists_connected_of (fun F => F.tw ≤ k)
    (fun F _ x hF => (tw_restrict x).trans hF) G H _ F rfl hk hF

/--
---
conclusion: Lax382186.ConnectedPatterns.exists_connected_td
---
As for `exists_connected`; elimination forests pull back along the embedding
of an induced sub-pattern, so treedepth does not grow.
-/
theorem exists_connected_td (k : ℕ) (G H : SGraph S) (h : ¬ HomEquivTd S k G H) :
    ∃ F : Pattern, F.Connected ∧ F.td ≤ k ∧ hom F G ≠ hom F H := by
  simp only [HomEquivTd, HomIndistinguishable, not_forall] at h
  obtain ⟨F, hk, hF⟩ := h
  exact exists_connected_of (fun F => F.td ≤ k)
    (fun F _ x hF => (td_restrict x).trans hF) G H _ F rfl hk hF

end Lax382186Proofs.ConnectedPatterns
