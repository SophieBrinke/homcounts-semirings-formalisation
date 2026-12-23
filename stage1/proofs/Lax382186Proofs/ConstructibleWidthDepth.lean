import Lax382186.ConstructibleWidthDepth
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Constructible patterns have bounded treewidth and treedepth

We prove `Lax382186.ConstructibleWidthDepth.tw_le_and_td_le` by induction
over `Constructible`, with two strengthened invariants for an
`L`-labelled pattern `F`:

* `RDec F k`: a rooted tree decomposition (given by a parent function with a
  strictly decreasing depth) with bags of size at most `k` whose root bag
  contains all labelled vertices;
* `TDec F q`: an elimination forest (strict ancestor relation with a rank
  function) on the unlabelled vertices, of height at most `q`, such that every
  edge between distinct vertices joins an ancestor to a descendant or touches
  a labelled vertex.
-/

namespace Lax382186Proofs.ConstructibleWidthDepth

open Lax382186.Patterns Lax382186.ConstructionTrees
open LabelledPattern

/-! ## Trees from parent functions -/

section ParentTree

variable {N : Type} (parent : N → N)

/-- The graph joining every node to its parent. -/
def parentGraph : SimpleGraph N := SimpleGraph.fromRel fun a b => parent a = b

variable {parent} {root : N} {depth : N → ℕ}

lemma adj_parent (hd : ∀ n, n ≠ root → depth (parent n) < depth n) {n : N}
    (hn : n ≠ root) : (parentGraph parent).Adj n (parent n) := by
  rw [parentGraph, SimpleGraph.fromRel_adj]
  refine ⟨fun h => ?_, Or.inl rfl⟩
  have := hd n hn
  rw [← h] at this
  exact lt_irrefl _ this

/-- A node set that is closed under taking parents, except at a single top
node, induces a connected subgraph. -/
lemma induce_connected (hd : ∀ n, n ≠ root → depth (parent n) < depth n)
    (S : Set N) (t : N) (ht : t ∈ S)
    (hS : ∀ n ∈ S, n ≠ t → n ≠ root ∧ parent n ∈ S) :
    ((parentGraph parent).induce S).Connected := by
  have key : ∀ m (n : N) (hn : n ∈ S), depth n = m →
      ((parentGraph parent).induce S).Reachable ⟨t, ht⟩ ⟨n, hn⟩ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro n hn hm
      by_cases hnt : n = t
      · have : (⟨n, hn⟩ : S) = ⟨t, ht⟩ := Subtype.ext hnt
        rw [this]
      · obtain ⟨hr, hp⟩ := hS n hn hnt
        have h1 : ((parentGraph parent).induce S).Adj ⟨n, hn⟩ ⟨parent n, hp⟩ :=
          adj_parent hd hr
        exact (ih _ (hm ▸ hd n hr) _ hp rfl).trans h1.reachable.symm
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  exact ⟨⟨t, ht⟩, fun w => key _ w.1 w.2 rfl⟩

lemma parentGraph_isTree [Finite N] (hr : parent root = root)
    (hd : ∀ n, n ≠ root → depth (parent n) < depth n) :
    (parentGraph parent).IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · have := induce_connected hd Set.univ root (Set.mem_univ _)
      (fun n _ h => ⟨h, Set.mem_univ _⟩)
    have hreach : ∀ n, (parentGraph parent).Reachable root n := by
      intro n
      have := this.preconnected ⟨root, Set.mem_univ _⟩ ⟨n, Set.mem_univ _⟩
      exact this.map (SimpleGraph.Embedding.induce Set.univ).toHom
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨root, hreach⟩
  · let f : {n // n ≠ root} → (parentGraph parent).edgeSet :=
      fun n => ⟨s(n.1, parent n.1), adj_parent hd n.2⟩
    have hf : Function.Bijective f := by
      constructor
      · rintro ⟨n, hn⟩ ⟨m, hm⟩ h
        have h' : s(n, parent n) = s(m, parent m) := congrArg Subtype.val h
        rw [Sym2.eq_iff] at h'
        rcases h' with ⟨h, -⟩ | ⟨h1, h2⟩
        · exact Subtype.ext h
        · have a := hd n hn
          have b := hd m hm
          rw [h2] at a
          rw [← h1] at b
          exact absurd (a.trans b) (lt_irrefl _)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeSet, parentGraph, SimpleGraph.fromRel_adj] at he
          obtain ⟨hab, h | h⟩ := he
          · have ha : a ≠ root := fun h' => hab (by rw [← h, h', hr])
            exact ⟨⟨a, ha⟩, by simp [f, h]⟩
          · have hb : b ≠ root := fun h' => hab (by rw [← h, h', hr])
            refine ⟨⟨b, hb⟩, ?_⟩
            simp only [f, h, Subtype.mk.injEq]
            exact Sym2.eq_swap
    rw [← Nat.card_congr (Equiv.ofBijective f hf), ← Finite.card_option,
      Nat.card_congr (Equiv.optionSubtypeNe root)]

end ParentTree

/-! ## The treewidth invariant -/

/-- A rooted tree decomposition of an `L`-labelled pattern with bags of size at
most `k` whose root bag contains every labelled vertex. The nodes containing a
vertex are closed under parents except at a single top node. -/
structure RDec {L : Type} (F : LabelledPattern L) (k : ℕ) where
  N : Type
  [fin : Fintype N]
  parent : N → N
  root : N
  depth : N → ℕ
  bag : N → Finset F.V
  parent_root : parent root = root
  depth_lt : ∀ n, n ≠ root → depth (parent n) < depth n
  edge_mem : ∀ e ∈ F.edges, ∃ n, ∀ v ∈ e, v ∈ bag n
  top : ∀ v, ∃ t, v ∈ bag t ∧ ∀ n, v ∈ bag n → n ≠ t → n ≠ root ∧ v ∈ bag (parent n)
  card_le : ∀ n, (bag n).card ≤ k
  label_mem : ∀ l, F.label l ∈ bag root

/-- For a labelled vertex, the top node is the root. -/
lemma RDec.up_of_label {L : Type} {F : LabelledPattern L} {k : ℕ} (D : RDec F k)
    {x : F.V} (hx : x ∈ Set.range F.label) {n : D.N} (hn : x ∈ D.bag n)
    (hne : n ≠ D.root) : x ∈ D.bag (D.parent n) := by
  obtain ⟨l, rfl⟩ := hx
  obtain ⟨t, -, hT⟩ := D.top (F.label l)
  have ht : D.root = t := by
    by_contra h
    exact (hT _ (D.label_mem l) h).1 rfl
  subst ht
  exact (hT n hn hne).2

/-! ## The treedepth invariant -/

/-- An elimination forest of height at most `q` on the unlabelled vertices of
an `L`-labelled pattern: every edge between distinct vertices joins an ancestor
and a descendant or touches a labelled vertex. -/
structure TDec {L : Type} (F : LabelledPattern L) (q : ℕ) where
  anc : F.V → F.V → Prop
  rank : F.V → ℕ
  anc_unl : ∀ u w, anc u w → u ∉ Set.range F.label ∧ w ∉ Set.range F.label
  trans : ∀ u w x, anc u w → anc w x → anc u x
  lin : ∀ u w x, anc u x → anc w x → u = w ∨ anc u w ∨ anc w u
  rank_lt : ∀ u w, anc u w → rank u < rank w
  rank_unl : ∀ v, v ∉ Set.range F.label → rank v < q
  edge : ∀ e ∈ F.edges, ∀ u ∈ e, ∀ w ∈ e, u ≠ w →
    anc u w ∨ anc w u ∨ u ∈ Set.range F.label ∨ w ∈ Set.range F.label

/-! ## Leaves -/

lemma rdec_leaf {L : Type} [Fintype L] (F : LabelledPattern L) (k : ℕ)
    (hk : Fintype.card L ≤ k) (hs : Function.Surjective F.label) :
    Nonempty (RDec F k) := by
  classical
  have := Fintype.ofFinite F.V
  exact ⟨{
    N := Unit
    parent := id
    root := ()
    depth := fun _ => 0
    bag := fun _ => Finset.univ
    parent_root := rfl
    depth_lt := fun n h => (h (Subsingleton.elim _ _)).elim
    edge_mem := fun _ _ => ⟨(), fun v _ => Finset.mem_univ v⟩
    top := fun v => ⟨(), Finset.mem_univ v, fun _ _ h => (h (Subsingleton.elim _ _)).elim⟩
    card_le := fun _ => Finset.card_univ.trans_le
      ((Fintype.card_le_of_surjective _ hs).trans hk)
    label_mem := fun _ => Finset.mem_univ _ }⟩

lemma tdec_leaf {L : Type} (F : LabelledPattern L) (q : ℕ)
    (hs : Function.Surjective F.label) : Nonempty (TDec F q) :=
  ⟨{ anc := fun _ _ => False
     rank := fun _ => 0
     anc_unl := fun _ _ h => h.elim
     trans := fun _ _ _ h => h.elim
     lin := fun _ _ _ h => h.elim
     rank_lt := fun _ _ h => h.elim
     rank_unl := fun v hv => (hv (hs v)).elim
     edge := fun _ _ u _ _ _ _ => Or.inr (Or.inr (Or.inl (hs u))) }⟩

/-! ## Gluing products -/

section Glue

variable {L : Type} {F₁ F₂ : LabelledPattern L}

lemma rigid_inl {x : F₁.V} (hx : x ∉ Set.range F₁.label) (z : F₁.V ⊕ F₂.V)
    (h : Quot.mk (GlueRel F₁ F₂) z = Quot.mk _ (Sum.inl x)) : z = Sum.inl x := by
  have key : ∀ a b, GlueRel F₁ F₂ a b → (a = Sum.inl x) = (b = Sum.inl x) := by
    rintro a b ⟨l, rfl, rfl⟩
    apply propext
    constructor
    · intro h
      exact absurd ⟨l, Sum.inl_injective h⟩ hx
    · intro h
      exact absurd h Sum.inr_ne_inl
  have : (z = Sum.inl x) = (Sum.inl x = (Sum.inl x : F₁.V ⊕ F₂.V)) :=
    congrArg (Quot.lift (fun a => a = Sum.inl x) key) h
  exact cast this.symm rfl

lemma rigid_inr {y : F₂.V} (hy : y ∉ Set.range F₂.label) (z : F₁.V ⊕ F₂.V)
    (h : Quot.mk (GlueRel F₁ F₂) z = Quot.mk _ (Sum.inr y)) : z = Sum.inr y := by
  have key : ∀ a b, GlueRel F₁ F₂ a b → (a = Sum.inr y) = (b = Sum.inr y) := by
    rintro a b ⟨l, rfl, rfl⟩
    apply propext
    constructor
    · intro h
      exact absurd h Sum.inl_ne_inr
    · intro h
      exact absurd ⟨l, Sum.inr_injective h⟩ hy
  have : (z = Sum.inr y) = (Sum.inr y = (Sum.inr y : F₁.V ⊕ F₂.V)) :=
    congrArg (Quot.lift (fun a => a = Sum.inr y) key) h
  exact cast this.symm rfl

lemma mem_range_inl (x : F₁.V) :
    (Quot.mk (GlueRel F₁ F₂) (Sum.inl x) : (F₁.glue F₂).V) ∈ Set.range (F₁.glue F₂).label ↔
      x ∈ Set.range F₁.label := by
  constructor
  · rintro ⟨l, hl⟩
    by_contra hx
    have := rigid_inl hx _ hl
    exact hx ⟨l, Sum.inl_injective this⟩
  · rintro ⟨l, rfl⟩
    exact ⟨l, rfl⟩

lemma mem_range_inr (y : F₂.V) :
    (Quot.mk (GlueRel F₁ F₂) (Sum.inr y) : (F₁.glue F₂).V) ∈ Set.range (F₁.glue F₂).label ↔
      y ∈ Set.range F₂.label := by
  constructor
  · rintro ⟨l, hl⟩
    by_contra hy
    exact Sum.inl_ne_inr (rigid_inr hy _ hl)
  · rintro ⟨l, rfl⟩
    exact ⟨l, Quot.sound ⟨l, rfl, rfl⟩⟩

lemma mem_glue_edges {e : Sym2 (F₁.glue F₂).V} (he : e ∈ (F₁.glue F₂).edges) :
    (∃ e₁ ∈ F₁.edges,
        Sym2.map (fun x => Quot.mk (GlueRel F₁ F₂) (Sum.inl x)) e₁ = e) ∨
      ∃ e₂ ∈ F₂.edges,
        Sym2.map (fun y => Quot.mk (GlueRel F₁ F₂) (Sum.inr y)) e₂ = e := by
  rcases Multiset.mem_add.mp he with h | h
  · exact Or.inl (Multiset.mem_map.mp h)
  · exact Or.inr (Multiset.mem_map.mp h)

lemma rdec_glue {k : ℕ} (D₁ : RDec F₁ k) (D₂ : RDec F₂ k) :
    Nonempty (RDec (F₁.glue F₂) k) := by
  classical
  have := D₁.fin
  have := D₂.fin
  let ι₁ : F₁.V → (F₁.glue F₂).V := fun x => Quot.mk _ (Sum.inl x)
  let ι₂ : F₂.V → (F₁.glue F₂).V := fun y => Quot.mk _ (Sum.inr y)
  let parent : D₁.N ⊕ D₂.N → D₁.N ⊕ D₂.N :=
    Sum.elim (fun n => Sum.inl (D₁.parent n))
      (fun n => if n = D₂.root then Sum.inl D₁.root else Sum.inr (D₂.parent n))
  let bag : D₁.N ⊕ D₂.N → Finset (F₁.glue F₂).V :=
    Sum.elim (fun n => (D₁.bag n).image ι₁) (fun n => (D₂.bag n).image ι₂)
  have hroot : ∀ l, (F₁.glue F₂).label l ∈ bag (Sum.inl D₁.root) :=
    fun l => Finset.mem_image_of_mem ι₁ (D₁.label_mem l)
  refine ⟨{
    N := D₁.N ⊕ D₂.N
    parent := parent
    root := Sum.inl D₁.root
    depth := Sum.elim D₁.depth (fun n => D₂.depth n + D₁.depth D₁.root + 1)
    bag := bag
    parent_root := by simp [parent, D₁.parent_root]
    depth_lt := ?_
    edge_mem := ?_
    top := ?_
    card_le := ?_
    label_mem := hroot }⟩
  · rintro (n | n) hn
    · have hn' : n ≠ D₁.root := fun h => hn (by rw [h])
      simpa [parent] using D₁.depth_lt n hn'
    · by_cases h : n = D₂.root
      · simp [parent, h]
      · have := D₂.depth_lt n h
        simp [parent, h]
        omega
  · intro e he
    rcases mem_glue_edges he with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · obtain ⟨n, hn⟩ := D₁.edge_mem e₁ he₁
      refine ⟨Sum.inl n, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv
      exact Finset.mem_image_of_mem ι₁ (hn a ha)
    · obtain ⟨n, hn⟩ := D₂.edge_mem e₂ he₂
      refine ⟨Sum.inr n, fun v hv => ?_⟩
      obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv
      exact Finset.mem_image_of_mem ι₂ (hn a ha)
  · intro a
    by_cases ha : a ∈ Set.range (F₁.glue F₂).label
    · obtain ⟨l, rfl⟩ := ha
      refine ⟨Sum.inl D₁.root, hroot l, ?_⟩
      rintro (n | n) hmem hne
      · have hn : n ≠ D₁.root := fun h => hne (by rw [h])
        obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp hmem
        have hxl : x ∈ Set.range F₁.label := by
          rw [← mem_range_inl (F₂ := F₂)]
          exact ⟨l, hxa.symm⟩
        refine ⟨hne, ?_⟩
        rw [← hxa]
        exact Finset.mem_image_of_mem ι₁ (D₁.up_of_label hxl hx hn)
      · obtain ⟨y, hy, hya⟩ := Finset.mem_image.mp hmem
        have hyl : y ∈ Set.range F₂.label := by
          rw [← mem_range_inr (F₁ := F₁)]
          exact ⟨l, hya.symm⟩
        refine ⟨Sum.inr_ne_inl, ?_⟩
        by_cases hn : n = D₂.root
        · simp only [parent, Sum.elim_inr, hn, if_true]
          exact hroot l
        · simp only [parent, Sum.elim_inr, hn, if_false]
          rw [← hya]
          exact Finset.mem_image_of_mem ι₂ (D₂.up_of_label hyl hy hn)
    · obtain ⟨z, rfl⟩ := Quot.exists_rep a
      rcases z with x | y
      · have hx : x ∉ Set.range F₁.label := fun h => ha ((mem_range_inl x).mpr h)
        obtain ⟨t, ht, hT⟩ := D₁.top x
        refine ⟨Sum.inl t, Finset.mem_image_of_mem ι₁ ht, ?_⟩
        rintro (n | n) hmem hne
        · obtain ⟨x', hx', hxa⟩ := Finset.mem_image.mp hmem
          have := Sum.inl_injective (rigid_inl hx _ hxa)
          subst this
          have hnt : n ≠ t := fun h => hne (by rw [h])
          obtain ⟨h1, h2⟩ := hT n hx' hnt
          exact ⟨fun h => h1 (Sum.inl_injective h), Finset.mem_image_of_mem ι₁ h2⟩
        · obtain ⟨y', -, hya⟩ := Finset.mem_image.mp hmem
          exact absurd (rigid_inl hx _ hya) Sum.inr_ne_inl
      · have hy : y ∉ Set.range F₂.label := fun h => ha ((mem_range_inr y).mpr h)
        obtain ⟨t, ht, hT⟩ := D₂.top y
        refine ⟨Sum.inr t, Finset.mem_image_of_mem ι₂ ht, ?_⟩
        rintro (n | n) hmem hne
        · obtain ⟨x', -, hxa⟩ := Finset.mem_image.mp hmem
          exact absurd (rigid_inr hy _ hxa) Sum.inl_ne_inr
        · obtain ⟨y', hy', hya⟩ := Finset.mem_image.mp hmem
          have := Sum.inr_injective (rigid_inr hy _ hya)
          subst this
          have hnt : n ≠ t := fun h => hne (by rw [h])
          obtain ⟨h1, h2⟩ := hT n hy' hnt
          refine ⟨Sum.inr_ne_inl, ?_⟩
          simp only [parent, Sum.elim_inr, h1, if_false]
          exact Finset.mem_image_of_mem ι₂ h2
  · rintro (n | n)
    · exact Finset.card_image_le.trans (D₁.card_le n)
    · exact Finset.card_image_le.trans (D₂.card_le n)

lemma tdec_glue {q : ℕ} (D₁ : TDec F₁ q) (D₂ : TDec F₂ q) :
    Nonempty (TDec (F₁.glue F₂) q) := by
  classical
  let ι₁ : F₁.V → (F₁.glue F₂).V := fun x => Quot.mk _ (Sum.inl x)
  let ι₂ : F₂.V → (F₁.glue F₂).V := fun y => Quot.mk _ (Sum.inr y)
  let r : F₁.V ⊕ F₂.V → ℕ :=
    Sum.elim (fun x => if x ∈ Set.range F₁.label then 0 else D₁.rank x)
      (fun y => if y ∈ Set.range F₂.label then 0 else D₂.rank y)
  have hr : ∀ a b, GlueRel F₁ F₂ a b → r a = r b := by
    rintro a b ⟨l, rfl, rfl⟩
    simp [r]
  let rank : (F₁.glue F₂).V → ℕ := Quot.lift r hr
  have rank₁ : ∀ x, x ∉ Set.range F₁.label → rank (ι₁ x) = D₁.rank x := by
    intro x hx
    show r (Sum.inl x) = _
    simp only [r, Sum.elim_inl]
    rw [if_neg hx]
  have rank₂ : ∀ y, y ∉ Set.range F₂.label → rank (ι₂ y) = D₂.rank y := by
    intro y hy
    show r (Sum.inr y) = _
    simp only [r, Sum.elim_inr]
    rw [if_neg hy]
  -- injectivity facts at unlabelled vertices
  have e11 : ∀ x x', x ∉ Set.range F₁.label → ι₁ x' = ι₁ x → x' = x :=
    fun x x' hx h => Sum.inl_injective (rigid_inl hx _ h)
  have e12 : ∀ x y, x ∉ Set.range F₁.label → ι₂ y ≠ ι₁ x :=
    fun x y hx h => Sum.inr_ne_inl (rigid_inl hx _ h)
  have e22 : ∀ y y', y ∉ Set.range F₂.label → ι₂ y' = ι₂ y → y' = y :=
    fun y y' hy h => Sum.inr_injective (rigid_inr hy _ h)
  have e21 : ∀ x y, y ∉ Set.range F₂.label → ι₁ x ≠ ι₂ y :=
    fun x y hy h => Sum.inl_ne_inr (rigid_inr hy _ h)
  refine ⟨{
    anc := fun a b => (∃ x y, D₁.anc x y ∧ a = ι₁ x ∧ b = ι₁ y) ∨
      (∃ x y, D₂.anc x y ∧ a = ι₂ x ∧ b = ι₂ y)
    rank := rank
    anc_unl := ?_
    trans := ?_
    lin := ?_
    rank_lt := ?_
    rank_unl := ?_
    edge := ?_ }⟩
  · rintro a b (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := D₁.anc_unl x y h
      exact ⟨fun h => h1 ((mem_range_inl x).mp h), fun h => h2 ((mem_range_inl y).mp h)⟩
    · obtain ⟨h1, h2⟩ := D₂.anc_unl x y h
      exact ⟨fun h => h1 ((mem_range_inr x).mp h), fun h => h2 ((mem_range_inr y).mp h)⟩
  · rintro a b c (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
      (⟨y', z, h', hy, rfl⟩ | ⟨y', z, h', hy, rfl⟩)
    · have := e11 y y' (D₁.anc_unl x y h).2 hy.symm
      subst this
      exact Or.inl ⟨x, z, D₁.trans _ _ _ h h', rfl, rfl⟩
    · exact absurd hy.symm (e12 y y' (D₁.anc_unl x y h).2)
    · exact absurd hy.symm (e21 y' y (D₂.anc_unl x y h).2)
    · have := e22 y y' (D₂.anc_unl x y h).2 hy.symm
      subst this
      exact Or.inr ⟨x, z, D₂.trans _ _ _ h h', rfl, rfl⟩
  · rintro a b c (⟨x, z, h, rfl, rfl⟩ | ⟨x, z, h, rfl, rfl⟩)
      (⟨y, z', h', rfl, hz⟩ | ⟨y, z', h', rfl, hz⟩)
    · have := e11 z z' (D₁.anc_unl x z h).2 hz.symm
      rw [this] at h'
      rcases D₁.lin x y z h h' with h'' | h'' | h''
      · exact Or.inl (by rw [h''])
      · exact Or.inr (Or.inl (Or.inl ⟨x, y, h'', rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨y, x, h'', rfl, rfl⟩))
    · exact absurd hz.symm (e12 z z' (D₁.anc_unl x z h).2)
    · exact absurd hz.symm (e21 z' z (D₂.anc_unl x z h).2)
    · have := e22 z z' (D₂.anc_unl x z h).2 hz.symm
      rw [this] at h'
      rcases D₂.lin x y z h h' with h'' | h'' | h''
      · exact Or.inl (by rw [h''])
      · exact Or.inr (Or.inl (Or.inr ⟨x, y, h'', rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨y, x, h'', rfl, rfl⟩))
  · rintro a b (⟨x, y, h, rfl, rfl⟩ | ⟨x, y, h, rfl, rfl⟩)
    · obtain ⟨h1, h2⟩ := D₁.anc_unl x y h
      rw [rank₁ x h1, rank₁ y h2]
      exact D₁.rank_lt x y h
    · obtain ⟨h1, h2⟩ := D₂.anc_unl x y h
      rw [rank₂ x h1, rank₂ y h2]
      exact D₂.rank_lt x y h
  · intro a ha
    obtain ⟨z, rfl⟩ := Quot.exists_rep a
    rcases z with x | y
    · have hx : x ∉ Set.range F₁.label := fun h => ha ((mem_range_inl x).mpr h)
      rw [rank₁ x hx]
      exact D₁.rank_unl x hx
    · have hy : y ∉ Set.range F₂.label := fun h => ha ((mem_range_inr y).mpr h)
      rw [rank₂ y hy]
      exact D₂.rank_unl y hy
  · intro e he u hu w hw huw
    rcases mem_glue_edges he with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩
    · obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hw
      have hxy : x ≠ y := fun h => huw (by rw [h])
      rcases D₁.edge e₁ he₁ x hx y hy hxy with h | h | h | h
      · exact Or.inl (Or.inl ⟨x, y, h, rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨y, x, h, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ((mem_range_inl x).mpr h)))
      · exact Or.inr (Or.inr (Or.inr ((mem_range_inl y).mpr h)))
    · obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hw
      have hxy : x ≠ y := fun h => huw (by rw [h])
      rcases D₂.edge e₂ he₂ x hx y hy hxy with h | h | h | h
      · exact Or.inl (Or.inr ⟨x, y, h, rfl, rfl⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨y, x, h, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ((mem_range_inr x).mpr h)))
      · exact Or.inr (Or.inr (Or.inr ((mem_range_inr y).mpr h)))

end Glue

/-! ## Removing a label -/

section Forget

variable {L : Type} {F : LabelledPattern (Option L)}

lemma rdec_forget {k : ℕ} (D : RDec F k) : Nonempty (RDec F.forget k) :=
  ⟨{ N := D.N
     fin := D.fin
     parent := D.parent
     root := D.root
     depth := D.depth
     bag := D.bag
     parent_root := D.parent_root
     depth_lt := D.depth_lt
     edge_mem := D.edge_mem
     top := D.top
     card_le := D.card_le
     label_mem := fun l => D.label_mem (some l) }⟩

lemma mem_range_forget (x : F.V) :
    x ∈ Set.range F.label ↔ x ∈ Set.range F.forget.label ∨ x = F.label none := by
  constructor
  · rintro ⟨l | l, rfl⟩
    · exact Or.inr rfl
    · exact Or.inl ⟨l, rfl⟩
  · rintro (⟨l, rfl⟩ | rfl)
    · exact ⟨some l, rfl⟩
    · exact ⟨none, rfl⟩

lemma tdec_forget {q : ℕ} (D : TDec F q) : Nonempty (TDec F.forget (q + 1)) := by
  classical
  set v₀ := F.label none with hv₀
  have hv₀A : v₀ ∈ Set.range F.label := ⟨none, rfl⟩
  have unl : ∀ x, x ∉ Set.range F.label → x ∉ Set.range F.forget.label ∧ x ≠ v₀ := by
    intro x hx
    rw [mem_range_forget] at hx
    exact not_or.mp hx
  let rk : F.V → ℕ := fun w => if w = v₀ then 0 else D.rank w + 1
  have rk_eq : ∀ w : F.V, w = v₀ → rk w = 0 := fun w h => if_pos h
  have rk_ne : ∀ w : F.V, w ≠ v₀ → rk w = D.rank w + 1 := fun w h => if_neg h
  refine ⟨{
    anc := fun u w => D.anc u w ∨
      (u = v₀ ∧ v₀ ∉ Set.range F.forget.label ∧ w ∉ Set.range F.forget.label ∧ w ≠ v₀)
    rank := rk
    anc_unl := ?_
    trans := ?_
    lin := ?_
    rank_lt := ?_
    rank_unl := ?_
    edge := ?_ }⟩
  · rintro u w (h | ⟨rfl, h1, h2, -⟩)
    · obtain ⟨h1, h2⟩ := D.anc_unl u w h
      exact ⟨(unl u h1).1, (unl w h2).1⟩
    · exact ⟨h1, h2⟩
  · rintro u w x (h | ⟨rfl, h1, h2, h3⟩) (h' | ⟨rfl, h1', h2', h3'⟩)
    · exact Or.inl (D.trans _ _ _ h h')
    · exact absurd hv₀A (D.anc_unl _ _ h).2
    · exact Or.inr ⟨rfl, h1, unl x (D.anc_unl _ _ h').2⟩
    · exact absurd rfl h3
  · rintro u w x (h | ⟨rfl, h1, h2, h3⟩) (h' | ⟨rfl, h1', h2', h3'⟩)
    · rcases D.lin u w x h h' with h'' | h'' | h''
      · exact Or.inl h''
      · exact Or.inr (Or.inl (Or.inl h''))
      · exact Or.inr (Or.inr (Or.inl h''))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, h1', unl u (D.anc_unl _ _ h).1⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨rfl, h1, unl w (D.anc_unl _ _ h').1⟩))
    · exact Or.inl rfl
  · rintro u w (h | ⟨rfl, -, -, h3⟩)
    · obtain ⟨h1, h2⟩ := D.anc_unl u w h
      have hu := (unl u h1).2
      have hw := (unl w h2).2
      exact lt_of_eq_of_lt (rk_ne u hu)
        (lt_of_lt_of_eq (Nat.succ_lt_succ (D.rank_lt u w h)) (rk_ne w hw).symm)
    · exact lt_of_eq_of_lt (rk_eq v₀ rfl)
        (lt_of_lt_of_eq (Nat.succ_pos _) (rk_ne w h3).symm)
  · intro w hw
    by_cases h : w = v₀
    · exact lt_of_eq_of_lt (rk_eq w h) (Nat.succ_pos _)
    · have hwA : w ∉ Set.range F.label := fun h' => ((mem_range_forget w).mp h').elim hw h
      exact lt_of_eq_of_lt (rk_ne w h) (Nat.succ_lt_succ (D.rank_unl w hwA))
  · intro e he u hu w hw huw
    rcases D.edge e he u hu w hw huw with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl (Or.inl h))
    · rcases (mem_range_forget u).mp h with h' | rfl
      · exact Or.inr (Or.inr (Or.inl h'))
      · by_cases hw' : w ∈ Set.range F.forget.label
        · exact Or.inr (Or.inr (Or.inr hw'))
        · by_cases hv : F.label none ∈ Set.range F.forget.label
          · exact Or.inr (Or.inr (Or.inl hv))
          · exact Or.inl (Or.inr ⟨rfl, hv, hw', fun h => huw h.symm⟩)
    · rcases (mem_range_forget w).mp h with h' | rfl
      · exact Or.inr (Or.inr (Or.inr h'))
      · by_cases hu' : u ∈ Set.range F.forget.label
        · exact Or.inr (Or.inr (Or.inl hu'))
        · by_cases hv : F.label none ∈ Set.range F.forget.label
          · exact Or.inr (Or.inr (Or.inr hv))
          · exact Or.inr (Or.inl (Or.inr ⟨rfl, hv, hu', huw⟩))

end Forget

/-! ## Isomorphisms -/

section Iso

variable {L : Type} {F F' : LabelledPattern L}

lemma mem_range_iso (g : F.V ≃ F'.V) (hl : ∀ l, g (F.label l) = F'.label l) (a : F'.V) :
    a ∈ Set.range F'.label ↔ g.symm a ∈ Set.range F.label := by
  constructor
  · rintro ⟨l, rfl⟩
    exact ⟨l, by rw [← hl l, Equiv.symm_apply_apply]⟩
  · rintro ⟨l, hl'⟩
    exact ⟨l, by rw [← hl l, hl', Equiv.apply_symm_apply]⟩

lemma edges_symm (g : F.V ≃ F'.V) (he : F.edges.map (Sym2.map g) = F'.edges) :
    F'.edges.map (Sym2.map g.symm) = F.edges := by
  rw [← he, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id F.edges]
  refine Multiset.map_congr rfl fun e _ => ?_
  simp [Sym2.map_map]

lemma rdec_iso {k : ℕ} (hiso : F.Isomorphic F') (D : RDec F k) : Nonempty (RDec F' k) := by
  classical
  obtain ⟨g, he, hl⟩ := hiso
  have := D.fin
  refine ⟨{
    N := D.N
    parent := D.parent
    root := D.root
    depth := D.depth
    bag := fun n => (D.bag n).map g.toEmbedding
    parent_root := D.parent_root
    depth_lt := D.depth_lt
    edge_mem := ?_
    top := ?_
    card_le := fun n => (Finset.card_map _).trans_le (D.card_le n)
    label_mem := fun l => by rw [← hl l]; exact Finset.mem_map_of_mem _ (D.label_mem l) }⟩
  · intro e he'
    rw [← he, Multiset.mem_map] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    obtain ⟨n, hn⟩ := D.edge_mem e₀ he₀
    refine ⟨n, fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_map_of_mem _ (hn a ha)
  · intro v
    obtain ⟨t, ht, hT⟩ := D.top (g.symm v)
    refine ⟨t, Finset.mem_map_equiv.mpr ht, fun n hn hnt => ?_⟩
    rw [Finset.mem_map_equiv] at hn ⊢
    exact hT n hn hnt

lemma tdec_iso {q : ℕ} (hiso : F.Isomorphic F') (D : TDec F q) : Nonempty (TDec F' q) := by
  obtain ⟨g, he, hl⟩ := hiso
  have hr := mem_range_iso g hl
  have he' := edges_symm g he
  refine ⟨{
    anc := fun a b => D.anc (g.symm a) (g.symm b)
    rank := fun a => D.rank (g.symm a)
    anc_unl := fun u w h => by
      rw [hr, hr]
      exact D.anc_unl _ _ h
    trans := fun u w x h h' => D.trans _ _ _ h h'
    lin := fun u w x h h' => by
      rcases D.lin _ _ _ h h' with h'' | h'' | h''
      · exact Or.inl (g.symm.injective h'')
      · exact Or.inr (Or.inl h'')
      · exact Or.inr (Or.inr h'')
    rank_lt := fun u w h => D.rank_lt _ _ h
    rank_unl := fun v hv => D.rank_unl _ (by rwa [hr] at hv)
    edge := ?_ }⟩
  intro e he₁ u hu w hw huw
  have hmem : Sym2.map g.symm e ∈ F.edges := by
    rw [← he']
    exact Multiset.mem_map_of_mem _ he₁
  have := D.edge _ hmem (g.symm u) (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) (g.symm w)
    (Sym2.mem_map.mpr ⟨w, hw, rfl⟩) (fun h => huw (g.symm.injective h))
  rw [hr, hr]
  exact this

end Iso

/-! ## Extensions -/

section Extend

variable {L L' : Type} {F : LabelledPattern L} {F' : LabelledPattern L'}
  {e : L → L'} {j : F.V → F'.V}

lemma mem_range_extend (hj : Function.Injective j)
    (label_comp : ∀ l, F'.label (e l) = j (F.label l))
    (new_fresh : ∀ l, l ∉ Set.range e → F'.label l ∉ Set.range j) (x : F.V) :
    j x ∈ Set.range F'.label ↔ x ∈ Set.range F.label := by
  constructor
  · rintro ⟨l, hl⟩
    by_cases hle : l ∈ Set.range e
    · obtain ⟨l₀, rfl⟩ := hle
      exact ⟨l₀, hj (by rw [← label_comp, hl])⟩
    · exact absurd ⟨x, hl.symm⟩ (new_fresh l hle)
  · rintro ⟨l, rfl⟩
    exact ⟨e l, label_comp l⟩

lemma unl_mem_range (new_labelled : ∀ v, v ∉ Set.range j → ∃ l, l ∉ Set.range e ∧ F'.label l = v)
    (v : F'.V) (hv : v ∉ Set.range F'.label) : v ∈ Set.range j := by
  by_contra h
  obtain ⟨l, -, hl⟩ := new_labelled v h
  exact hv ⟨l, hl⟩

lemma rdec_extend [Fintype L'] {k : ℕ} (card_le : Fintype.card L' ≤ k)
    (hj : Function.Injective j)
    (edges_eq : F'.edges = F.edges.map (Sym2.map j))
    (label_comp : ∀ l, F'.label (e l) = j (F.label l))
    (new_labelled : ∀ v, v ∉ Set.range j → ∃ l, l ∉ Set.range e ∧ F'.label l = v)
    (new_fresh : ∀ l, l ∉ Set.range e → F'.label l ∉ Set.range j)
    (D : RDec F k) : Nonempty (RDec F' k) := by
  classical
  have := D.fin
  have hr := mem_range_extend hj label_comp new_fresh
  let jj : F.V ↪ F'.V := ⟨j, hj⟩
  let parent : Option D.N → Option D.N :=
    fun n => n.elim none fun n => if n = D.root then none else some (D.parent n)
  let bag : Option D.N → Finset F'.V :=
    fun n => n.elim (Finset.univ.image F'.label) fun n => (D.bag n).map jj
  have hroot : ∀ l, F'.label l ∈ bag none :=
    fun l => Finset.mem_image_of_mem _ (Finset.mem_univ l)
  refine ⟨{
    N := Option D.N
    parent := parent
    root := none
    depth := fun n => n.elim 0 fun n => D.depth n + 1
    bag := bag
    parent_root := rfl
    depth_lt := ?_
    edge_mem := ?_
    top := ?_
    card_le := ?_
    label_mem := hroot }⟩
  · rintro (_ | n) hn
    · exact absurd rfl hn
    · by_cases h : n = D.root
      · simp [parent, h]
      · have := D.depth_lt n h
        simp [parent, h]
        omega
  · intro e' he'
    rw [edges_eq, Multiset.mem_map] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    obtain ⟨n, hn⟩ := D.edge_mem e₀ he₀
    refine ⟨some n, fun v hv => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.mp hv
    exact Finset.mem_map_of_mem jj (hn a ha)
  · intro v
    by_cases hv : v ∈ Set.range F'.label
    · obtain ⟨l, rfl⟩ := hv
      refine ⟨none, hroot l, ?_⟩
      rintro (_ | n) hmem hne
      · exact absurd rfl hne
      · refine ⟨hne, ?_⟩
        obtain ⟨x, hx, hxv⟩ := Finset.mem_map.mp hmem
        have hxl : x ∈ Set.range F.label := (hr x).mp ⟨l, hxv.symm⟩
        by_cases h : n = D.root
        · simp only [parent, Option.elim, h, if_true]
          exact hroot l
        · simp only [parent, Option.elim, h, if_false]
          rw [← hxv]
          exact Finset.mem_map_of_mem jj (D.up_of_label hxl hx h)
    · obtain ⟨x, rfl⟩ := unl_mem_range new_labelled v hv
      obtain ⟨t, ht, hT⟩ := D.top x
      refine ⟨some t, Finset.mem_map_of_mem jj ht, ?_⟩
      rintro (_ | n) hmem hne
      · obtain ⟨l, -, hl⟩ := Finset.mem_image.mp hmem
        exact absurd ⟨l, hl⟩ hv
      · obtain ⟨x', hx', hxv⟩ := Finset.mem_map.mp hmem
        have := hj hxv
        subst this
        have hnt : n ≠ t := fun h => hne (by rw [h])
        obtain ⟨h1, h2⟩ := hT n hx' hnt
        refine ⟨Option.some_ne_none n, ?_⟩
        simp only [parent, Option.elim, h1, if_false]
        exact Finset.mem_map_of_mem jj h2
  · rintro (_ | n)
    · exact Finset.card_image_le.trans (Finset.card_univ.trans_le card_le)
    · exact (Finset.card_map _).trans_le (D.card_le n)

lemma tdec_extend {q : ℕ}
    (hj : Function.Injective j)
    (edges_eq : F'.edges = F.edges.map (Sym2.map j))
    (label_comp : ∀ l, F'.label (e l) = j (F.label l))
    (new_labelled : ∀ v, v ∉ Set.range j → ∃ l, l ∉ Set.range e ∧ F'.label l = v)
    (new_fresh : ∀ l, l ∉ Set.range e → F'.label l ∉ Set.range j)
    (D : TDec F q) : Nonempty (TDec F' q) := by
  classical
  have hr := mem_range_extend hj label_comp new_fresh
  let rank : F'.V → ℕ := fun a => if h : ∃ x, j x = a then D.rank h.choose else 0
  have hrank : ∀ x, rank (j x) = D.rank x := by
    intro x
    have h : ∃ y, j y = j x := ⟨x, rfl⟩
    simp only [rank, dif_pos h]
    rw [hj h.choose_spec]
  refine ⟨{
    anc := fun a b => ∃ x y, D.anc x y ∧ a = j x ∧ b = j y
    rank := rank
    anc_unl := ?_
    trans := ?_
    lin := ?_
    rank_lt := ?_
    rank_unl := ?_
    edge := ?_ }⟩
  · rintro a b ⟨x, y, h, rfl, rfl⟩
    obtain ⟨h1, h2⟩ := D.anc_unl x y h
    exact ⟨fun h => h1 ((hr x).mp h), fun h => h2 ((hr y).mp h)⟩
  · rintro a b c ⟨x, y, h, rfl, rfl⟩ ⟨y', z, h', hy, rfl⟩
    have := hj hy
    subst this
    exact ⟨x, z, D.trans _ _ _ h h', rfl, rfl⟩
  · rintro a b c ⟨x, z, h, rfl, rfl⟩ ⟨y, z', h', rfl, hz⟩
    have := hj hz
    subst this
    rcases D.lin x y z h h' with h'' | h'' | h''
    · exact Or.inl (by rw [h''])
    · exact Or.inr (Or.inl ⟨x, y, h'', rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨y, x, h'', rfl, rfl⟩)
  · rintro a b ⟨x, y, h, rfl, rfl⟩
    rw [hrank, hrank]
    exact D.rank_lt x y h
  · intro v hv
    obtain ⟨x, rfl⟩ := unl_mem_range new_labelled v hv
    rw [hrank]
    exact D.rank_unl x fun h => hv ((hr x).mpr h)
  · intro e' he' u hu w hw huw
    rw [edges_eq, Multiset.mem_map] at he'
    obtain ⟨e₀, he₀, rfl⟩ := he'
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.mp hw
    have hxy : x ≠ y := fun h => huw (by rw [h])
    rcases D.edge e₀ he₀ x hx y hy hxy with h | h | h | h
    · exact Or.inl ⟨x, y, h, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨y, x, h, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ((hr x).mpr h)))
    · exact Or.inr (Or.inr (Or.inr ((hr y).mpr h)))

end Extend

/-! ## The induction -/

theorem constructible_invariants {k q : ℕ} {L : Type} {F : LabelledPattern L}
    (h : Constructible k q F) : Nonempty (RDec F k) ∧ Nonempty (TDec F q) := by
  induction h with
  | leaf F hk hs => exact ⟨rdec_leaf F _ hk hs, tdec_leaf F _ hs⟩
  | glue _ _ ih₁ ih₂ =>
    obtain ⟨⟨R₁⟩, ⟨T₁⟩⟩ := ih₁
    obtain ⟨⟨R₂⟩, ⟨T₂⟩⟩ := ih₂
    exact ⟨rdec_glue R₁ R₂, tdec_glue T₁ T₂⟩
  | forget _ ih =>
    obtain ⟨⟨R⟩, ⟨T⟩⟩ := ih
    exact ⟨rdec_forget R, tdec_forget T⟩
  | iso hiso _ ih =>
    obtain ⟨⟨R⟩, ⟨T⟩⟩ := ih
    exact ⟨rdec_iso hiso R, tdec_iso hiso T⟩
  | extend F' e j hk _ hj hedges hlab hnew hfresh _ ih =>
    obtain ⟨⟨R⟩, ⟨T⟩⟩ := ih
    exact ⟨rdec_extend hk hj hedges hlab hnew hfresh R,
      tdec_extend hj hedges hlab hnew hfresh T⟩

/-! ## From the invariants to treewidth and treedepth -/

theorem tw_le_of_rdec (F : Pattern) (k : ℕ) (D : RDec F.unlabelled k) :
    F.tw ≤ k - 1 := by
  classical
  have := D.fin
  unfold Pattern.tw
  apply Nat.sInf_le
  refine ⟨{
    Node := D.N
    tree := parentGraph D.parent
    isTree := parentGraph_isTree D.parent_root D.depth_lt
    bag := D.bag
    vertex_mem_bag := fun v => by
      obtain ⟨t, ht, -⟩ := D.top v
      exact ⟨t, ht⟩
    edge_mem_bag := ?_
    bag_indices_connected := fun v => by
      obtain ⟨t, ht, hT⟩ := D.top v
      exact induce_connected D.depth_lt {i | v ∈ D.bag i} t ht hT }, fun i => ?_⟩
  · intro u v huv
    rw [Pattern.underlying, SimpleGraph.fromRel_adj] at huv
    rcases huv.2 with h | h
    · obtain ⟨n, hn⟩ := D.edge_mem _ h
      exact ⟨n, hn u (Sym2.mem_mk_left _ _), hn v (Sym2.mem_mk_right _ _)⟩
    · obtain ⟨n, hn⟩ := D.edge_mem _ h
      exact ⟨n, hn u (Sym2.mem_mk_right _ _), hn v (Sym2.mem_mk_left _ _)⟩
  · exact (D.card_le i).trans (by omega)

theorem td_le_of_tdec (F : Pattern) (q : ℕ) (D : TDec F.unlabelled q) : F.td ≤ q := by
  classical
  unfold Pattern.td
  apply Nat.sInf_le
  have hunl : ∀ v, v ∉ Set.range F.unlabelled.label := fun _ ⟨l, _⟩ => l.elim
  refine ⟨⟨D.anc, ⟨fun a b c => D.trans a b c⟩, ⟨fun a h => lt_irrefl _ (D.rank_lt a a h)⟩,
    fun u v w h => D.lin u v w h.1 h.2⟩, ?_,
    fun v => ⟨D.rank v, D.rank_unl v (hunl v)⟩, fun u v h => D.rank_lt u v h⟩
  intro u v huv
  rw [Pattern.underlying, SimpleGraph.fromRel_adj] at huv
  obtain ⟨hne, h | h⟩ := huv
  · rcases D.edge _ h u (Sym2.mem_mk_left _ _) v (Sym2.mem_mk_right _ _) hne with
      h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (hunl u h').elim
    · exact (hunl v h').elim
  · rcases D.edge _ h u (Sym2.mem_mk_right _ _) v (Sym2.mem_mk_left _ _) hne with
      h' | h' | h' | h'
    · exact Or.inl h'
    · exact Or.inr h'
    · exact (hunl u h').elim
    · exact (hunl v h').elim

/--
---
conclusion: Lax382186.ConstructibleWidthDepth.tw_le_and_td_le
---
Induction over construction trees with two strengthened invariants: a rooted
tree decomposition with bags of size at most `k` whose root bag holds all
labelled vertices (glued at the roots for products), and an elimination
forest of height at most `q` on the unlabelled vertices covering all edges
not touching a label (a forgotten label becomes a new root above everything).
-/
theorem tw_le_and_td_le (k q : ℕ) (F : Pattern) (h : InT k q F) :
    F.tw ≤ k - 1 ∧ F.td ≤ q := by
  obtain ⟨⟨R⟩, ⟨T⟩⟩ := constructible_invariants h
  exact ⟨tw_le_of_rdec F k R, td_le_of_tdec F q T⟩

end Lax382186Proofs.ConstructibleWidthDepth
