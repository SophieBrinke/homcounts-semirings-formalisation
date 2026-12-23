import Lax382186.HomCountsAsFormulas
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Homomorphism counts as primitive positive sentences (Lemmas 4.2 and 4.3)

Both lemmas are proved from three rules for partial homomorphism sums `Val`
(sum over the maps agreeing with a given one outside a set `W`): splitting off one
vertex (`∃`), products of independent parts (`∧`), and edge atoms. `Rep` records that a
formula computes such a partial sum, reading the remaining vertices `v` from the
variables `c v`. Lemma 4.3 recurses along an elimination forest (variable = depth);
Lemma 4.2 eliminates vertices leaf by leaf along a tree decomposition whose bags are
coloured injectively with `tw + 1` variables. Lemma 2.6 is not used.
-/

namespace Lax382186Proofs.HomCountsAsFormulas

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic

/-! ## Partial homomorphism sums -/

section Val

variable {S : Type} [CommSemiring S] {V : Type} [Finite V]

/-- The product `∏_{e ∈ M} π_G(g e)` over a multiset of edges. -/
def edgeProd (G : SGraph S) (M : Multiset (Sym2 V)) (g : V → G.V) : S :=
  (M.map fun e => G.weight (Sym2.map g e)).prod

open Classical in
/-- The partial count: sum over the maps agreeing with `h` outside `W`. -/
noncomputable def Val (G : SGraph S) (W : Finset V) (M : Multiset (Sym2 V)) (h : V → G.V) :
    S :=
  ∑ᶠ g : V → G.V, if (∀ v, v ∉ W → g v = h v) then edgeProd G M g else 0

omit [Finite V] in
lemma edgeProd_congr (G : SGraph S) (M : Multiset (Sym2 V)) {g g' : V → G.V}
    (hg : ∀ e ∈ M, ∀ v ∈ e, g v = g' v) : edgeProd G M g = edgeProd G M g' := by
  unfold edgeProd
  congr 1
  refine Multiset.map_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | _ x y =>
    have h1 := hg _ he x (Sym2.mem_mk_left x y)
    have h2 := hg _ he y (Sym2.mem_mk_right x y)
    simp [h1, h2]

omit [Finite V] in
lemma edgeProd_add (G : SGraph S) (M₁ M₂ : Multiset (Sym2 V)) (g : V → G.V) :
    edgeProd G (M₁ + M₂) g = edgeProd G M₁ g * edgeProd G M₂ g := by
  simp [edgeProd, Multiset.map_add, Multiset.prod_add]

lemma Val_empty (G : SGraph S) (M : Multiset (Sym2 V)) (h : V → G.V) :
    Val G ∅ M h = edgeProd G M h := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.V
  unfold Val
  rw [finsum_eq_sum_of_fintype]
  have : ∀ g : V → G.V, (∀ v, v ∉ (∅ : Finset V) → g v = h v) ↔ g = h := by
    intro g; simp [funext_iff]
  simp_rw [this]
  simp

lemma Val_insert (G : SGraph S) (W : Finset V) (M : Multiset (Sym2 V)) (h : V → G.V)
    {u : V} (hu : u ∉ W) [DecidableEq V] :
    Val G (insert u W) M h = ∑ᶠ t : G.V, Val G W M (Function.update h u t) := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite G.V
  unfold Val
  simp_rw [finsum_eq_sum_of_fintype]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun g _ => ?_
  have key : ∀ t : G.V, (∀ v, v ∉ W → g v = Function.update h u t v) ↔
      (t = g u ∧ ∀ v, v ∉ insert u W → g v = h v) := by
    intro t
    constructor
    · intro H
      refine ⟨by simpa using (H u hu).symm, fun v hv => ?_⟩
      rw [Finset.mem_insert, not_or] at hv
      simpa [Function.update_of_ne hv.1] using H v hv.2
    · rintro ⟨rfl, H⟩ v hv
      by_cases hvu : v = u
      · subst hvu; simp
      · rw [Function.update_of_ne hvu]
        exact H v (by simp [hvu, hv])
  simp_rw [key]
  rw [Finset.sum_eq_single (g u)]
  · simp
  · intro t _ ht; simp [ht]
  · simp

lemma Val_congr (G : SGraph S) (M : Multiset (Sym2 V)) [DecidableEq V] :
    ∀ (W : Finset V) (h h' : V → G.V), (∀ e ∈ M, ∀ v ∈ e, v ∉ W → h v = h' v) →
      Val G W M h = Val G W M h' := by
  intro W
  induction W using Finset.induction_on with
  | empty =>
    intro h h' H
    rw [Val_empty, Val_empty]
    exact edgeProd_congr G M fun e he v hv => H e he v hv (by simp)
  | insert u W hu ih =>
    intro h h' H
    rw [Val_insert G W M h hu, Val_insert G W M h' hu]
    refine finsum_congr fun t => ih _ _ fun e he v hv hvW => ?_
    by_cases hvu : v = u
    · subst hvu; simp
    · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
      exact H e he v hv (by simp [hvu, hvW])

lemma Val_add_edgeProd (G : SGraph S) (M₁ M₂ : Multiset (Sym2 V)) [DecidableEq V] :
    ∀ (W : Finset V) (h : V → G.V), (∀ e ∈ M₂, ∀ v ∈ e, v ∉ W) →
      Val G W (M₁ + M₂) h = Val G W M₁ h * edgeProd G M₂ h := by
  intro W
  induction W using Finset.induction_on with
  | empty => intro h _; rw [Val_empty, Val_empty, edgeProd_add]
  | insert u W hu ih =>
    intro h H
    have := Fintype.ofFinite G.V
    rw [Val_insert G W _ h hu, Val_insert G W _ h hu]
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih _ fun e he v hv hvW => H e he v hv (by simp [hvW])]
    congr 1
    refine edgeProd_congr G M₂ fun e he v hv => ?_
    have : v ≠ u := fun h' => H e he v hv (by simp [h'])
    rw [Function.update_of_ne this]

lemma Val_union (G : SGraph S) (M₁ M₂ : Multiset (Sym2 V)) [DecidableEq V] (W₁ : Finset V) :
    ∀ (W₂ : Finset V) (h : V → G.V), Disjoint W₁ W₂ →
      (∀ e ∈ M₁, ∀ v ∈ e, v ∉ W₂) → (∀ e ∈ M₂, ∀ v ∈ e, v ∉ W₁) →
      Val G (W₁ ∪ W₂) (M₁ + M₂) h = Val G W₁ M₁ h * Val G W₂ M₂ h := by
  intro W₂
  induction W₂ using Finset.induction_on with
  | empty =>
    intro h _ _ H₂
    rw [Finset.union_empty, Val_empty, Val_add_edgeProd G M₁ M₂ W₁ h H₂]
  | insert u W hu ih =>
    intro h hdisj H₁ H₂
    have huW₁ : u ∉ W₁ := fun h' => Finset.disjoint_left.mp hdisj h' (by simp)
    have hu' : u ∉ W₁ ∪ W := by simp [huW₁, hu]
    have := Fintype.ofFinite G.V
    rw [Finset.union_insert, Val_insert G _ _ h hu', Val_insert G W _ h hu,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [ih _ (Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hdisj)
      (fun e he v hv hvW => H₁ e he v hv (by simp [hvW])) H₂]
    congr 1
    refine Val_congr G M₁ W₁ _ _ fun e he v hv _ => ?_
    have : v ≠ u := fun h' => H₁ e he v hv (by simp [h'])
    rw [Function.update_of_ne this]

omit [Finite V] in
lemma Val_univ [Fintype V] (G : SGraph S) (M : Multiset (Sym2 V)) (h : V → G.V) :
    Val G Finset.univ M h = ∑ᶠ g : V → G.V, edgeProd G M g := by
  unfold Val
  refine finsum_congr fun g => ?_
  simp

end Val

/-! ## Formulas representing partial counts -/

section Rep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- `φ` computes the partial count of the edges `M` in which the vertices of `W` are
summed out, while every other vertex `v` (all of them lying in `Y`) is read from the
variable `c v`. -/
structure Rep (S : Type) [CommSemiring S] (c : V → ℕ) (φ : Formula) (W : Finset V)
    (M : Multiset (Sym2 V)) (Y : Set V) : Prop where
  eval : ∀ (G : SGraph S) (a : ℕ → G.V), φ.eval G a = Val G W M (a ∘ c)
  verts : ∀ e ∈ M, ∀ v ∈ e, v ∈ W ∨ v ∈ Y
  free : ∀ i ∈ φ.freeVars, ∃ v ∈ Y, c v = i
  disj : ∀ v ∈ W, v ∉ Y
  vars : ∀ i ∈ φ.vars, ∃ v, c v = i
  pp : φ.IsPrimitivePositive

variable {S : Type} [CommSemiring S] {c : V → ℕ}

omit [Fintype V] [DecidableEq V] in
lemma Rep.mono {φ : Formula} {W : Finset V} {M : Multiset (Sym2 V)} {Y Y' : Set V}
    (h : Rep S c φ W M Y) (hY : Y ⊆ Y') (hW : ∀ v ∈ W, v ∉ Y') : Rep S c φ W M Y' where
  eval := h.eval
  verts e he v hv := (h.verts e he v hv).imp_right fun h' => hY h'
  free i hi := let ⟨v, hv, hvi⟩ := h.free i hi; ⟨v, hY hv, hvi⟩
  disj := hW
  vars := h.vars
  pp := h.pp

lemma Rep.and {φ₁ φ₂ : Formula} {W₁ W₂ : Finset V} {M₁ M₂ : Multiset (Sym2 V)} {Y : Set V}
    (h₁ : Rep S c φ₁ W₁ M₁ Y) (h₂ : Rep S c φ₂ W₂ M₂ Y) (hd : Disjoint W₁ W₂) :
    Rep S c (.and φ₁ φ₂) (W₁ ∪ W₂) (M₁ + M₂) Y where
  eval G a := by
    rw [Formula.eval, h₁.eval, h₂.eval, Val_union G M₁ M₂ W₁ W₂ _ hd]
    · intro e he v hv hvW
      rcases h₁.verts e he v hv with h | h
      · exact Finset.disjoint_left.mp hd h hvW
      · exact h₂.disj v hvW h
    · intro e he v hv hvW
      rcases h₂.verts e he v hv with h | h
      · exact Finset.disjoint_left.mp hd hvW h
      · exact h₁.disj v hvW h
  verts e he v hv := by
    rcases Multiset.mem_add.mp he with he | he
    · rcases h₁.verts e he v hv with h | h
      · exact Or.inl (Finset.mem_union_left _ h)
      · exact Or.inr h
    · rcases h₂.verts e he v hv with h | h
      · exact Or.inl (Finset.mem_union_right _ h)
      · exact Or.inr h
  free i hi := by
    simp only [Formula.freeVars, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact h₁.free i hi
    · exact h₂.free i hi
  disj v hv := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact h₁.disj v hv
    · exact h₂.disj v hv
  vars i hi := by
    simp only [Formula.vars, Finset.mem_union] at hi
    rcases hi with hi | hi
    · exact h₁.vars i hi
    · exact h₂.vars i hi
  pp := ⟨h₁.pp, h₂.pp⟩

lemma Rep.ex {φ : Formula} {W : Finset V} {M : Multiset (Sym2 V)} {Y : Set V} {u : V}
    (h : Rep S c φ W M Y) (hu : u ∈ Y) (hinj : ∀ v ∈ Y, c v = c u → v = u) :
    Rep S c (.ex (c u) φ) (insert u W) M (Y \ {u}) where
  eval G a := by
    have huW : u ∉ W := fun h' => h.disj u h' hu
    rw [Formula.eval, Val_insert G W M _ huW]
    refine finsum_congr fun t => ?_
    rw [h.eval]
    refine Val_congr G M W _ _ fun e he v hv hvW => ?_
    have hvY : v ∈ Y := (h.verts e he v hv).resolve_left hvW
    by_cases hvu : v = u
    · subst hvu; simp
    · have : c v ≠ c u := fun h' => hvu (hinj v hvY h')
      simp [Function.update_of_ne this, Function.update_of_ne hvu]
  verts e he v hv := by
    rcases h.verts e he v hv with h' | h'
    · exact Or.inl (Finset.mem_insert_of_mem h')
    · by_cases hvu : v = u
      · exact Or.inl (by simp [hvu])
      · exact Or.inr ⟨h', hvu⟩
  free i hi := by
    simp only [Formula.freeVars, Finset.mem_erase] at hi
    obtain ⟨v, hv, hvi⟩ := h.free i hi.2
    refine ⟨v, ⟨hv, fun h' => hi.1 ?_⟩, hvi⟩
    rw [← hvi, Set.mem_singleton_iff.mp h']
  disj v hv := by
    rcases Finset.mem_insert.mp hv with hv | hv
    · subst hv; exact fun h' => h'.2 rfl
    · exact fun h' => h.disj v hv h'.1
  vars i hi := by
    simp only [Formula.vars, Finset.mem_insert] at hi
    rcases hi with hi | hi
    · exact ⟨u, hi.symm⟩
    · exact h.vars i hi
  pp := h.pp

omit [DecidableEq V] in
lemma Rep.eqSelf {Y : Set V} {y : V} (hy : y ∈ Y) :
    Rep S c (.eq (c y) (c y)) ∅ 0 Y where
  eval G a := by
    rw [Val_empty]; simp [Formula.eval, edgeProd]
  verts e he := by simp at he
  free i hi := by
    simp only [Formula.freeVars, Finset.mem_insert, Finset.mem_singleton, or_self] at hi
    exact ⟨y, hy, hi.symm⟩
  disj v hv := by simp at hv
  vars i hi := by
    simp only [Formula.vars, Finset.mem_insert, Finset.mem_singleton, or_self] at hi
    exact ⟨y, hi.symm⟩
  pp := trivial

/-- The atom `E x_{c u} x_{c v}` for the edge `e = uv`. -/
noncomputable def atom (c : V → ℕ) (e : Sym2 V) : Formula :=
  .rel (c (Quot.out e).1) (c (Quot.out e).2)

omit [DecidableEq V] in
lemma Rep.atom {Y : Set V} {e : Sym2 V} (he : ∀ v ∈ e, v ∈ Y) :
    Rep S c (atom c e) ∅ {e} Y where
  eval G a := by
    rw [Val_empty]
    have : e = s((Quot.out e).1, (Quot.out e).2) := (Quot.out_eq e).symm
    simp only [HomCountsAsFormulas.atom, Formula.eval, edgeProd, Multiset.map_singleton,
      Multiset.prod_singleton]
    conv_rhs => rw [this]
    rfl
  verts e' he' v hv := by
    rw [Multiset.mem_singleton] at he'
    subst he'
    exact Or.inr (he v hv)
  free i hi := by
    have h1 : (Quot.out e).1 ∈ e := Sym2.out_fst_mem e
    have h2 : (Quot.out e).2 ∈ e := Sym2.out_snd_mem e
    simp only [HomCountsAsFormulas.atom, Formula.freeVars, Finset.mem_insert,
      Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · exact ⟨_, he _ h1, hi.symm⟩
    · exact ⟨_, he _ h2, hi.symm⟩
  disj v hv := by simp at hv
  vars i hi := by
    simp only [HomCountsAsFormulas.atom, Formula.vars, Finset.mem_insert,
      Finset.mem_singleton] at hi
    rcases hi with hi | hi
    · exact ⟨_, hi.symm⟩
    · exact ⟨_, hi.symm⟩
  pp := trivial

omit [DecidableEq V] in
lemma Rep.sentence {φ : Formula} {M : Multiset (Sym2 V)} (h : Rep S c φ Finset.univ M ∅) :
    φ.IsSentence ∧ ∀ G : SGraph S, φ.value G = ∑ᶠ g : V → G.V, edgeProd G M g := by
  refine ⟨?_, fun G => ?_⟩
  · rw [Formula.IsSentence, Finset.eq_empty_iff_forall_notMem]
    intro i hi
    obtain ⟨v, hv, -⟩ := h.free i hi
    exact hv
  · rw [Formula.value, h.eval, Val_univ]

/-- A constraint: a formula with the data of the partial count it represents. -/
structure Cst (V : Type) where
  φ : Formula
  W : Finset V
  M : Multiset (Sym2 V)
  Y : Set V

/-- The conjunction of the formulas of a list of constraints, ending in `β`. -/
def conjL (L : List (Cst V)) (β : Formula) : Formula :=
  L.foldr (fun C ψ => .and C.φ ψ) β

/-- The union of the eliminated sets of a list of constraints. -/
def wU (L : List (Cst V)) : Finset V :=
  L.foldr (fun C s => C.W ∪ s) ∅

/-- The sum of the edge multisets of a list of constraints. -/
def mS (L : List (Cst V)) : Multiset (Sym2 V) :=
  (L.map Cst.M).sum

omit [Fintype V] in
lemma mem_wU {L : List (Cst V)} {v : V} : v ∈ wU L ↔ ∃ C ∈ L, v ∈ C.W := by
  induction L with
  | nil => simp [wU]
  | cons C L ih =>
    simp only [wU, List.foldr_cons, Finset.mem_union, List.mem_cons] at ih ⊢
    rw [ih]
    constructor
    · rintro (h | ⟨D, hD, h⟩)
      · exact ⟨C, Or.inl rfl, h⟩
      · exact ⟨D, Or.inr hD, h⟩
    · rintro ⟨D, rfl | hD, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨D, hD, h⟩

lemma Rep.fold {β : Formula} {Wβ : Finset V} {Mβ : Multiset (Sym2 V)} {Y : Set V}
    (hβ : Rep S c β Wβ Mβ Y) : ∀ (L : List (Cst V)), (∀ C ∈ L, Rep S c C.φ C.W C.M Y) →
      L.Pairwise (fun C D => Disjoint C.W D.W) → (∀ C ∈ L, Disjoint C.W Wβ) →
      Rep S c (conjL L β) (wU L ∪ Wβ) (mS L + Mβ) Y
  | [], _, _, _ => by simpa [conjL, wU, mS] using hβ
  | C :: L, hL, hP, hD => by
    have ih := Rep.fold hβ L (fun D hD => hL D (List.mem_cons_of_mem _ hD))
      (List.pairwise_cons.mp hP).2 (fun D hD' => hD D (List.mem_cons_of_mem _ hD'))
    have h := Rep.and (hL C List.mem_cons_self) ih (by
      rw [Finset.disjoint_left]
      intro v hvC hv
      rcases Finset.mem_union.mp hv with hv | hv
      · obtain ⟨D, hD', hvD⟩ := mem_wU.mp hv
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hP).1 D hD') hvC hvD
      · exact Finset.disjoint_left.mp (hD C List.mem_cons_self) hvC hv)
    have e1 : wU (C :: L) ∪ Wβ = C.W ∪ (wU L ∪ Wβ) := by
      simp [wU, Finset.union_assoc]
    have e2 : mS (C :: L) + Mβ = C.M + (mS L + Mβ) := by
      simp [mS, add_assoc]
    rw [e1, e2]
    exact h

end Rep

/-! ## Conjunctions of edge atoms -/

section Atoms

variable {V : Type} [Fintype V] [DecidableEq V] {S : Type} [CommSemiring S] {c : V → ℕ}

/-- The conjunction of the edge atoms of `M`, ending in `x_i = x_i`. -/
noncomputable def atomsF (c : V → ℕ) (M : Multiset (Sym2 V)) (i : ℕ) : Formula :=
  (M.toList.map (atom c)).foldr .and (.eq i i)

lemma Rep.atomsF {Y : Set V} {y : V} (hy : y ∈ Y) (M : Multiset (Sym2 V))
    (hM : ∀ e ∈ M, ∀ v ∈ e, v ∈ Y) : Rep S c (atomsF c M (c y)) ∅ M Y := by
  have key : ∀ l : List (Sym2 V), (∀ e ∈ l, ∀ v ∈ e, v ∈ Y) →
      Rep S c ((l.map (HomCountsAsFormulas.atom c)).foldr .and (.eq (c y) (c y))) ∅ (↑l) Y := by
    intro l
    induction l with
    | nil => intro _; simpa using (Rep.eqSelf (S := S) (c := c) hy)
    | cons e l ih =>
      intro hl
      have h := Rep.and (Rep.atom (S := S) (c := c) (hl e List.mem_cons_self))
        (ih fun e' he' => hl e' (List.mem_cons_of_mem _ he')) (Finset.disjoint_empty_left _)
      simpa [Multiset.singleton_add] using h
  simpa [HomCountsAsFormulas.atomsF] using key M.toList (by simpa using hM)

omit [Fintype V] [DecidableEq V] in
lemma qr_atomsF (M : Multiset (Sym2 V)) (i : ℕ) : (atomsF c M i).qr = 0 := by
  unfold atomsF
  induction M.toList with
  | nil => rfl
  | cons e l ih => simp [Formula.qr, ih, atom]

end Atoms

/-! ## Treedepth: recursion along an elimination forest -/

section TD

open Lax183560.AncestorForest

variable {V : Type} [Fintype V] [DecidableEq V]

open Classical in
/-- The edges of `M` with an endpoint in `U`. -/
noncomputable def touch (M : Multiset (Sym2 V)) (U : Finset V) : Multiset (Sym2 V) :=
  M.filter fun e => ∃ v ∈ e, v ∈ U

lemma mem_touch {M : Multiset (Sym2 V)} {U : Finset V} {e : Sym2 V} :
    e ∈ touch M U ↔ e ∈ M ∧ ∃ v ∈ e, v ∈ U := by
  classical
  unfold touch
  rw [Multiset.mem_filter]

/-- The vertices outside `U` that are ancestors of a vertex of `U`. -/
def ancOut (A : AncestorForest V) (U : Finset V) : Set V :=
  {v | v ∉ U ∧ ∃ x ∈ U, A.ancestor v x}

lemma td_main (S : Type) [CommSemiring S] (A : AncestorForest V) {k : ℕ} (rank : V → Fin k)
    (hrank : ∀ u v, A.ancestor u v → rank u < rank v) (M : Multiset (Sym2 V))
    (hcomp : ∀ e ∈ M, ∀ x ∈ e, ∀ y ∈ e, x = y ∨ A.ancestor x y ∨ A.ancestor y x) :
    ∀ n (U : Finset V), U.card = n → (∀ x ∈ U, ∀ y, A.ancestor x y → y ∈ U) → U.Nonempty →
      ∃ φ, Rep S (fun v => (rank v : ℕ)) φ U (touch M U) (ancOut A U) ∧
        ∀ j : ℕ, (∀ u ∈ U, j ≤ (rank u : ℕ)) → φ.qr ≤ k - j := by
  classical
  have trans : ∀ x y z, A.ancestor x y → A.ancestor y z → A.ancestor x z :=
    fun x y z => A.transitive.trans x y z
  have irrefl : ∀ x, ¬ A.ancestor x x := fun x => A.irreflexive.irrefl x
  have lin := A.ancestors_linearly_ordered
  have hrk : ∀ u v, A.ancestor u v → (rank u : ℕ) < rank v := fun u v h =>
    Fin.lt_def.mp (hrank u v h)
  set c : V → ℕ := fun v => (rank v : ℕ) with hc
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hn hdc hne
  obtain ⟨r, hrU, hrmin⟩ := U.exists_min_image (fun v => (rank v : ℕ)) hne
  have hroot : ∀ x ∈ U, ¬ A.ancestor x r := fun x hx h => by
    have := hrk _ _ h; have := hrmin x hx; omega
  set D : Finset V := Finset.univ.filter (fun y => A.ancestor r y) with hD
  have hmemD : ∀ y, y ∈ D ↔ A.ancestor r y := by simp [D]
  have hrD : r ∉ D := fun h => irrefl r ((hmemD r).mp h)
  have hDU : D ⊆ U := fun y hy => hdc r hrU y ((hmemD y).mp hy)
  set Ur : Finset V := insert r D with hUr
  have hmemUr : ∀ y, y ∈ Ur ↔ y = r ∨ A.ancestor r y := by
    intro y; rw [Finset.mem_insert, hmemD]
  have hUrU : Ur ⊆ U := Finset.insert_subset hrU hDU
  set U' : Finset V := U \ Ur with hU'
  -- an endpoint outside `Ur` of an edge touching `Ur` is an ancestor of `r`
  have hE1 : ∀ e ∈ M, ∀ x ∈ e, x ∈ Ur → ∀ v ∈ e, v ∉ Ur → A.ancestor v r := by
    intro e he x hxe hx v hv hvUr
    rw [hmemUr] at hx hvUr
    push Not at hvUr
    rcases hcomp e he x hxe v hv with h | h | h
    · subst h; rcases hx with hx | hx
      · exact absurd hx hvUr.1
      · exact absurd hx hvUr.2
    · rcases hx with hx | hx
      · subst hx; exact absurd h hvUr.2
      · exact absurd (trans _ _ _ hx h) hvUr.2
    · rcases hx with hx | hx
      · subst hx; exact h
      · rcases lin v r x ⟨h, hx⟩ with h' | h' | h'
        · exact absurd h' hvUr.1
        · exact h'
        · exact absurd h' hvUr.2
  have hAUr : ∀ v ∈ ancOut A Ur, A.ancestor v r := by
    rintro v ⟨hvUr, x, hx, hvx⟩
    rw [hmemUr] at hx hvUr
    push Not at hvUr
    rcases hx with hx | hx
    · subst hx; exact hvx
    · rcases lin v r x ⟨hvx, hx⟩ with h' | h' | h'
      · exact absurd h' hvUr.1
      · exact h'
      · exact absurd h' hvUr.2
  -- the inner formula, below the quantifier for `r`
  set Yr : Set V := insert r (ancOut A Ur) with hYr
  set Mr : Multiset (Sym2 V) := (touch M Ur).filter (fun e => ¬ ∃ v ∈ e, v ∈ D) with hMr
  have hMrv : ∀ e ∈ Mr, ∀ v ∈ e, v ∈ Yr := by
    intro e he v hv
    rw [hMr, Multiset.mem_filter, mem_touch] at he
    obtain ⟨⟨heM, x, hxe, hxUr⟩, hnD⟩ := he
    have hvD : v ∉ D := fun h => hnD ⟨v, hv, h⟩
    by_cases hvr : v = r
    · exact Or.inl hvr
    · have hvUr : v ∉ Ur := by rw [Finset.mem_insert]; push Not; exact ⟨hvr, hvD⟩
      exact Or.inr ⟨hvUr, r, Finset.mem_insert_self _ _, hE1 e heM x hxe hxUr v hv hvUr⟩
  have hatoms : Rep S c (atomsF c Mr (c r)) ∅ Mr Yr :=
    Rep.atomsF (Set.mem_insert _ _) Mr hMrv
  have hDrank : ∀ u ∈ D, (rank r : ℕ) + 1 ≤ rank u := fun u hu => hrk _ _ ((hmemD u).mp hu)
  have hDdc : ∀ x ∈ D, ∀ y, A.ancestor x y → y ∈ D := fun x hx y hxy =>
    (hmemD y).mpr (trans _ _ _ ((hmemD x).mp hx) hxy)
  obtain ⟨inner, hinner, hqi⟩ : ∃ inner, Rep S c inner D (Mr + touch M D) Yr ∧
      inner.qr ≤ k - ((rank r : ℕ) + 1) := by
    rcases D.eq_empty_or_nonempty with hDe | hDne
    · have h0 : touch M D = 0 := by
        rw [Multiset.eq_zero_iff_forall_notMem]
        intro e he
        obtain ⟨-, v, -, hv⟩ := mem_touch.mp he
        rw [hDe] at hv; simp at hv
      refine ⟨atomsF c Mr (c r), ?_, by rw [qr_atomsF]; omega⟩
      rw [h0, add_zero, hDe]
      exact hatoms
    · have hcard : D.card < n := by
        rw [← hn]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨hDU, fun h => hrD (h ▸ hrU)⟩)
      obtain ⟨φD, hφD, hqD⟩ := ih _ hcard D rfl hDdc hDne
      have hφD' : Rep S c φD D (touch M D) Yr := by
        refine hφD.mono ?_ ?_
        · rintro v ⟨hvD, x, hx, hvx⟩
          rcases lin v r x ⟨hvx, (hmemD x).mp hx⟩ with h' | h' | h'
          · exact Or.inl h'
          · refine Or.inr ⟨?_, r, Finset.mem_insert_self _ _, h'⟩
            rw [hmemUr]; push Not
            exact ⟨fun h => irrefl _ (h ▸ h'), fun h => irrefl _ (trans _ _ _ h h')⟩
          · exact absurd ((hmemD v).mpr h') hvD
        · intro v hv hvY
          rcases hvY with hvY | hvY
          · exact hrD (hvY ▸ hv)
          · exact hvY.1 (Finset.mem_insert_of_mem hv)
      refine ⟨.and (atomsF c Mr (c r)) φD, ?_, ?_⟩
      · have := Rep.and hatoms hφD' (Finset.disjoint_empty_left _)
        rwa [Finset.empty_union] at this
      · simp only [Formula.qr, qr_atomsF]
        have := hqD ((rank r : ℕ) + 1) hDrank
        omega
  have hinj : ∀ v ∈ Yr, c v = c r → v = r := by
    intro v hv hcv
    rcases hv with hv | hv
    · exact hv
    · have := hrk _ _ (hAUr v hv)
      simp only [hc] at hcv
      omega
  have hψ := Rep.ex hinner (Set.mem_insert r _) hinj
  have hE3 : touch M Ur = Mr + touch M D := by
    rw [hMr, add_comm]
    conv_lhs => rw [← Multiset.filter_add_not (fun e => ∃ v ∈ e, v ∈ D) (touch M Ur)]
    congr 1
    unfold touch
    rw [Multiset.filter_filter]
    refine Multiset.filter_congr fun e _ => ?_
    constructor
    · rintro ⟨h, -⟩; exact h
    · rintro ⟨v, hv, hvD⟩
      exact ⟨⟨v, hv, hvD⟩, v, hv, Finset.mem_insert_of_mem hvD⟩
  have hψ' : Rep S c (.ex (c r) inner) Ur (touch M Ur) (ancOut A U) := by
    rw [hE3]
    refine hψ.mono ?_ ?_
    · rintro v ⟨hv, hvr⟩
      rcases hv with hv | hv
      · exact absurd hv hvr
      · have := hAUr v hv
        exact ⟨fun h => hroot v h this, r, hrU, this⟩
    · intro v hv hvA
      exact hvA.1 (hUrU hv)
  have hqψ : ∀ j : ℕ, (∀ u ∈ U, j ≤ (rank u : ℕ)) → (Formula.ex (c r) inner).qr ≤ k - j := by
    intro j hj
    have := hj r hrU
    have := (rank r).isLt
    simp only [Formula.qr]
    omega
  have hE2 : touch M U = touch M Ur + touch M U' := by
    unfold touch
    rw [Multiset.filter_add_filter]
    have h0 : Multiset.filter (fun e => (∃ v ∈ e, v ∈ Ur) ∧ ∃ v ∈ e, v ∈ U') M = 0 := by
      rw [Multiset.filter_eq_nil]
      rintro e he ⟨⟨x, hx, hxUr⟩, y, hy, hyU'⟩
      rw [hU', Finset.mem_sdiff] at hyU'
      exact hroot y hyU'.1 (hE1 e he x hx hxUr y hy hyU'.2)
    rw [h0, add_zero]
    refine Multiset.filter_congr fun e _ => ?_
    constructor
    · rintro ⟨v, hv, hvU⟩
      by_cases h : v ∈ Ur
      · exact Or.inl ⟨v, hv, h⟩
      · exact Or.inr ⟨v, hv, Finset.mem_sdiff.mpr ⟨hvU, h⟩⟩
    · rintro (⟨v, hv, h⟩ | ⟨v, hv, h⟩)
      · exact ⟨v, hv, hUrU h⟩
      · exact ⟨v, hv, (Finset.mem_sdiff.mp h).1⟩
  rcases U'.eq_empty_or_nonempty with hU'e | hU'ne
  · have hUeq : U = Ur := by
      refine Finset.Subset.antisymm ?_ hUrU
      rw [hU'] at hU'e
      exact Finset.sdiff_eq_empty_iff_subset.mp hU'e
    have h0 : touch M U' = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro e he
      obtain ⟨-, v, -, hv⟩ := mem_touch.mp he
      rw [hU'e] at hv; simp at hv
    refine ⟨.ex (c r) inner, ?_, hqψ⟩
    rw [hE2, h0, add_zero]
    clear_value Ur
    subst hUeq
    exact hψ'
  · have hcard : U'.card < n := by
      rw [← hn]
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.sdiff_subset, fun h => by
          have : r ∈ U' := h ▸ hrU
          exact (Finset.mem_sdiff.mp this).2 (Finset.mem_insert_self _ _)⟩)
    have hU'dc : ∀ x ∈ U', ∀ y, A.ancestor x y → y ∈ U' := by
      intro x hx y hxy
      rw [hU', Finset.mem_sdiff] at hx ⊢
      refine ⟨hdc x hx.1 y hxy, fun hy => ?_⟩
      rw [hmemUr] at hy hx
      push Not at hx
      rcases hy with hy | hy
      · subst hy; exact hroot x hx.1 hxy
      · rcases lin r x y ⟨hy, hxy⟩ with h' | h' | h'
        · exact hx.2.1 h'.symm
        · exact hx.2.2 h'
        · exact hroot x hx.1 h'
    obtain ⟨φ', hφ', hq'⟩ := ih _ hcard U' rfl hU'dc hU'ne
    have hφ'' : Rep S c φ' U' (touch M U') (ancOut A U) := by
      refine hφ'.mono ?_ ?_
      · rintro v ⟨hvU', x, hx, hvx⟩
        refine ⟨fun hvU => ?_, x, (Finset.mem_sdiff.mp hx).1, hvx⟩
        have hvUr : v ∈ Ur := by
          by_contra h; exact hvU' (Finset.mem_sdiff.mpr ⟨hvU, h⟩)
        have hxUr : x ∈ Ur := by
          rw [hmemUr] at hvUr ⊢
          rcases hvUr with h | h
          · subst h; exact Or.inr hvx
          · exact Or.inr (trans _ _ _ h hvx)
        exact (Finset.mem_sdiff.mp hx).2 hxUr
      · intro v hv hvA
        exact hvA.1 (Finset.mem_sdiff.mp hv).1
    have h := Rep.and hψ' hφ'' Finset.disjoint_sdiff
    rw [Finset.union_sdiff_of_subset hUrU, ← hE2] at h
    refine ⟨_, h, fun j hj => ?_⟩
    simp only [Formula.qr]
    have h1 := hqψ j hj
    have h2 := hq' j fun u hu => hj u (Finset.mem_sdiff.mp hu).1
    simp only [Formula.qr] at h1
    omega

end TD

/-! ## Lemma 4.3 -/

section TDMain

open Lax183560.AncestorForest Lax183560.TreeDepth

/-- Every finite graph has an elimination forest: a path ordered by an enumeration. -/
lemma hasTreedepthAtMost_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasTreedepthAtMost G (Fintype.card V) := by
  let e := Fintype.equivFin V
  let A : AncestorForest V :=
    { ancestor := fun u v => e u < e v,
      transitive := ⟨fun _ _ _ => lt_trans⟩,
      irreflexive := ⟨fun _ => lt_irrefl _⟩,
      ancestors_linearly_ordered := fun u v _ _ => by
        rcases lt_trichotomy (e u) (e v) with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl (e.injective h)
        · exact Or.inr (Or.inr h) }
  refine ⟨A, ?_, e, fun _ _ h => h⟩
  intro u v huv
  rcases lt_trichotomy (e u) (e v) with h | h | h
  · exact Or.inl h
  · exact absurd (e.injective h) huv.ne
  · exact Or.inr h

/-- The edges of a pattern are comparable in an elimination forest of its underlying
graph. -/
lemma edge_comparable (F : Pattern) {R : F.V → F.V → Prop}
    (hadj : ∀ ⦃u v : F.V⦄, F.underlying.Adj u v → R u v ∨ R v u) :
    ∀ e ∈ F.edges, ∀ x ∈ e, ∀ y ∈ e, x = y ∨ R x y ∨ R y x := by
  intro e he x hx y hy
  by_cases hxy : x = y
  · exact Or.inl hxy
  right
  have : e = s(x, y) := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
  apply hadj
  rw [Pattern.underlying, SimpleGraph.fromRel_adj]
  exact ⟨hxy, Or.inl (this ▸ he)⟩

lemma touch_univ {V : Type} [Fintype V] [DecidableEq V] (M : Multiset (Sym2 V)) :
    touch M Finset.univ = M := by
  classical
  unfold touch
  rw [Multiset.filter_eq_self]
  intro e _
  exact ⟨_, Sym2.out_fst_mem e, Finset.mem_univ _⟩

/--
---
conclusion: Lax382186.HomCountsAsFormulas.exists_pp_qr_le_td
---
Recursion along an elimination forest of height `td(F)`: a vertex `r` is quantified
with the variable `x_{depth(r)}`, conjoined with the atoms of the edges from `r` to
its ancestors and with the formulas of its subtrees; distinct subtrees are combined by
`∧`. The value is computed by the general rules for partial homomorphism sums
(a direct argument; Lemma 2.6 is not used).
-/
theorem exists_pp_qr_le_td {S : Type} [CommSemiring S] (F : Pattern) :
    ∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.qr ≤ F.td ∧
      ∀ G : SGraph S, φ.value G = hom F G := by
  classical
  have : Fintype F.V := Fintype.ofFinite _
  have hmem : HasTreedepthAtMost F.underlying F.td := by
    unfold Pattern.td treedepth
    exact Nat.sInf_mem (s := {k | HasTreedepthAtMost F.underlying k})
      ⟨_, hasTreedepthAtMost_card F.underlying⟩
  obtain ⟨A, hadj, rank, hrank⟩ := hmem
  obtain ⟨φ, hφ, hq⟩ := td_main S A rank hrank F.edges (edge_comparable F hadj) _
    Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _) Finset.univ_nonempty
  have hanc : ancOut A Finset.univ = ∅ := by
    ext v; simp [ancOut]
  rw [touch_univ, hanc] at hφ
  obtain ⟨hs, hv⟩ := hφ.sentence
  refine ⟨φ, hφ.pp, hs, by simpa using hq 0 (fun _ _ => Nat.zero_le _), fun G => ?_⟩
  rw [hv G]
  rfl

end TDMain

/-! ## Tree decompositions: private vertices, leaf removal and colourings -/

section Trees

variable {V : Type} [DecidableEq V]

/-- The nodes whose bags contain a fixed vertex are connected by walks inside them. -/
def BagPre {N : Type} (T : SimpleGraph N) (B : N → Finset V) : Prop :=
  ∀ v s t, v ∈ B s → v ∈ B t → ∃ p : T.Walk s t, ∀ x ∈ p.support, v ∈ B x

omit [DecidableEq V] in
lemma bagPre_of_treeDecomposition {G : SimpleGraph V}
    (D : Lax228581.Treewidth.TreeDecomposition G) : BagPre D.tree D.bag := by
  intro v s t hs ht
  obtain ⟨q⟩ := (D.bag_indices_connected v).preconnected ⟨s, hs⟩ ⟨t, ht⟩
  refine ⟨q.map (SimpleGraph.Embedding.induce _).toHom, fun x hx => ?_⟩
  have e := SimpleGraph.Walk.support_map (SimpleGraph.Embedding.induce
    {i | v ∈ D.bag i}).toHom q
  erw [e, List.mem_map] at hx
  obtain ⟨y, -, rfl⟩ := hx
  exact y.2

omit [DecidableEq V] in
/-- A vertex in the bag of a leaf but not in the bag of its neighbour occurs in no other
bag. -/
lemma only_leaf {N : Type} {T : SimpleGraph N} {B : N → Finset V} (hB : BagPre T B)
    {ℓ p : N} (hp : ∀ q, T.Adj ℓ q → q = p) {v : V} (hvℓ : v ∈ B ℓ) (hvp : v ∉ B p)
    {t : N} (hvt : v ∈ B t) : t = ℓ := by
  by_contra hne
  obtain ⟨w, hw⟩ := hB v ℓ t hvℓ hvt
  have hnil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne (Ne.symm hne)
  have hsnd := hp _ (SimpleGraph.Walk.adj_snd hnil)
  have := hw _ (w.getVert_mem_support 1)
  exact hvp (hsnd ▸ this)

lemma bagPre_erase {N : Type} {T : SimpleGraph N} {B : N → Finset V} (hB : BagPre T B)
    (u : V) : BagPre T (fun t => (B t).erase u) := by
  intro v s t hs ht
  rw [Finset.mem_erase] at hs ht
  obtain ⟨w, hw⟩ := hB v s t hs.2 ht.2
  exact ⟨w, fun x hx => Finset.mem_erase.mpr ⟨hs.1, hw x hx⟩⟩

omit [DecidableEq V] in
lemma bagPre_removeLeaf {N : Type} {T : SimpleGraph N} {B : N → Finset V} (hB : BagPre T B)
    {ℓ : N} (hℓ : (T.neighborSet ℓ).Subsingleton) :
    BagPre (T.induce ({ℓ}ᶜ : Set N)) (fun x => B x.1) := by
  classical
  intro v s t hs ht
  obtain ⟨w, hw⟩ := hB v s.1 t.1 hs ht
  have hpath := w.bypass_isPath
  have hnot : ℓ ∉ w.bypass.support :=
    hpath.isTrail.not_mem_support_of_subsingleton_neighborSet
      (fun h => s.2 (h ▸ rfl)) (fun h => t.2 (h ▸ rfl)) hℓ
  have hsub : ∀ x ∈ w.bypass.support, x ∈ ({ℓ}ᶜ : Set N) := fun x hx h =>
    hnot ((Set.mem_singleton_iff.mp h) ▸ hx)
  refine ⟨w.bypass.induce _ hsub, fun x hx => ?_⟩
  rw [SimpleGraph.Walk.support_induce, List.mem_attachWith] at hx
  exact hw _ (w.support_bypass_subset_support hx)

/-- Extending a colouring injective on `P` to the new vertices `X`. -/
lemma extend_colouring (w : ℕ) (c' : V → ℕ) (hc' : ∀ v, c' v < w + 1) (P X : Finset V)
    (hinj : Set.InjOn c' ↑P) (hcard : X.card + P.card ≤ w + 1) :
    ∃ c : V → ℕ, (∀ v, c v < w + 1) ∧ (∀ v ∉ X, c v = c' v) ∧ Set.InjOn c ↑(X ∪ P) := by
  classical
  set avail := Finset.range (w + 1) \ P.image c' with havail
  have hav : X.card ≤ avail.card := by
    have h1 := Finset.le_card_sdiff (P.image c') (Finset.range (w + 1))
    rw [← havail] at h1
    have h2 : (P.image c').card ≤ P.card := Finset.card_image_le
    rw [Finset.card_range] at h1
    omega
  obtain ⟨f⟩ : Nonempty (X ↪ avail) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe, Fintype.card_coe]; exact hav)
  have hf : ∀ x : X, (f x : ℕ) ∈ Finset.range (w + 1) \ P.image c' := fun x => (f x).2
  refine ⟨fun v => if h : v ∈ X then (f ⟨v, h⟩ : ℕ) else c' v, ?_, ?_, ?_⟩
  · intro v
    dsimp only
    split_ifs with h
    · have := hf ⟨v, h⟩
      rw [Finset.mem_sdiff, Finset.mem_range] at this
      exact this.1
    · exact hc' v
  · intro v hv; simp [hv]
  · intro x hx y hy hxy
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hx hy
    dsimp only at hxy
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · rw [dif_pos hxX, dif_pos hyX] at hxy
      have := f.injective (Subtype.ext hxy)
      simpa using this
    · rw [dif_pos hxX, dif_neg hyX] at hxy
      have hyP : y ∈ P := hy.resolve_left hyX
      have := hf ⟨x, hxX⟩
      rw [Finset.mem_sdiff] at this
      exact absurd (Finset.mem_image.mpr ⟨y, hyP, hxy.symm⟩) this.2
    · rw [dif_neg hxX, dif_pos hyX] at hxy
      have hxP : x ∈ P := hx.resolve_left hxX
      have := hf ⟨y, hyX⟩
      rw [Finset.mem_sdiff] at this
      exact absurd (Finset.mem_image.mpr ⟨x, hxP, hxy⟩) this.2
    · rw [dif_neg hxX, dif_neg hyX] at hxy
      exact hinj (hx.resolve_left hxX) (hy.resolve_left hyX) hxy

/-- A colouring with `w + 1` colours that is injective on every bag. -/
lemma exists_colouring (w : ℕ) : ∀ n (N : Type) [Fintype N] (T : SimpleGraph N)
    (B : N → Finset V), Fintype.card N = n → T.IsTree → BagPre T B →
    (∀ t, (B t).card ≤ w + 1) →
    ∃ c : V → ℕ, (∀ v, c v < w + 1) ∧ ∀ t, Set.InjOn c ↑(B t) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N _ T B hn hT hB hcard
  have hne : Nonempty N := hT.connected.nonempty
  by_cases hnt : Nontrivial N
  · obtain ⟨ℓ, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hconn := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
    obtain ⟨p, hℓp, hpu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hp : ∀ q, T.Adj ℓ q → q = p := hpu
    have hsub : (T.neighborSet ℓ).Subsingleton := fun a ha b hb =>
      (hp a ha).trans (hp b hb).symm
    have hpℓ : p ≠ ℓ := hℓp.ne.symm
    set N' := ↥({ℓ}ᶜ : Set N)
    have hcardN : Fintype.card N' < n := by
      rw [← hn]
      refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
        (b := ℓ) ?_
      rintro ⟨x, hx⟩
      exact x.2 hx
    obtain ⟨c', hc'b, hc'i⟩ := ih _ hcardN N' (T.induce ({ℓ}ᶜ : Set N))
      (fun x => B x.1) rfl ⟨hconn, hT.isAcyclic.induce _⟩ (bagPre_removeLeaf hB hsub)
      (fun x => hcard x.1)
    obtain ⟨c, hcb, hcX, hci⟩ := extend_colouring w c' hc'b (B ℓ ∩ B p) (B ℓ \ B p)
      (Set.InjOn.mono (by simp) (hc'i ⟨p, hpℓ⟩))
      (by rw [Finset.card_sdiff_add_card_inter]; exact hcard ℓ)
    refine ⟨c, hcb, fun t => ?_⟩
    by_cases htℓ : t = ℓ
    · subst htℓ
      rwa [Finset.sdiff_union_inter] at hci
    · intro x hx y hy hxy
      have hxX : x ∉ B ℓ \ B p := fun h =>
        htℓ (only_leaf hB hp (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2 hx)
      have hyX : y ∉ B ℓ \ B p := fun h =>
        htℓ (only_leaf hB hp (Finset.mem_sdiff.mp h).1 (Finset.mem_sdiff.mp h).2 hy)
      rw [hcX x hxX, hcX y hyX] at hxy
      exact hc'i ⟨t, htℓ⟩ hx hy hxy
  · rw [not_nontrivial_iff_subsingleton] at hnt
    obtain ⟨t₀⟩ := hne
    obtain ⟨c, hcb, -, hci⟩ := extend_colouring w (fun _ => 0) (fun _ => Nat.succ_pos _)
      ∅ (B t₀) (by simp) (by simpa using hcard t₀)
    refine ⟨c, hcb, fun t => ?_⟩
    rw [Subsingleton.elim t t₀]
    simpa using hci

end Trees

/-! ## Treewidth: elimination along a tree decomposition -/

section Elim

variable {V : Type} [Fintype V] [DecidableEq V] {S : Type} [CommSemiring S] {c : V → ℕ}

/-- The invariant of the elimination: a list of constraints, each living in a bag. -/
structure Inv (S : Type) [CommSemiring S] (c : V → ℕ) {N : Type} [Fintype N]
    (B : N → Finset V) (L : List (Cst V)) : Prop where
  inj : ∀ t, Set.InjOn c ↑(B t)
  rep : ∀ C ∈ L, Rep S c C.φ C.W C.M C.Y
  pw : L.Pairwise (fun C D => Disjoint C.W D.W)
  home : ∀ C ∈ L, ∃ t, C.Y ⊆ ↑(B t)
  away : ∀ C ∈ L, Disjoint C.W (Finset.univ.biUnion B)

/-- A formula computing the whole partial count of a list of constraints, after the
remaining vertices `R` have been summed out. -/
def Sol (S : Type) [CommSemiring S] (c : V → ℕ) (R : Finset V) (L : List (Cst V)) : Prop :=
  ∃ φ W, Rep S c φ W (mS L) ∅ ∧ R ⊆ W ∧ ∀ C ∈ L, C.W ⊆ W

omit [Fintype V] [DecidableEq V] in
lemma mS_filter (L : List (Cst V)) (p : Cst V → Bool) :
    mS (L.filter p) + mS (L.filter (fun C => !p C)) = mS L := by
  induction L with
  | nil => simp [mS]
  | cons C L ih =>
    by_cases h : p C = true
    · simp only [List.filter_cons, h, Bool.not_true, ite_true] at ih ⊢
      simp only [mS, List.map_cons, List.sum_cons, Bool.false_eq_true, ite_false] at ih ⊢
      rw [add_assoc, ih]
    · simp only [List.filter_cons, h, Bool.not_false, Bool.false_eq_true, ite_false,
        ite_true] at ih ⊢
      simp only [mS, List.map_cons, List.sum_cons] at ih ⊢
      rw [add_left_comm, ih]

lemma elimStep {N : Type} [Fintype N] {B : N → Finset V} {L : List (Cst V)}
    (hI : Inv S c B L) {t₀ : N} {u : V} (hu : u ∈ B t₀) (hpriv : ∀ t, u ∈ B t → t = t₀)
    (hrec : ∀ L' : List (Cst V), Inv S c (fun t => (B t).erase u) L' →
      (Finset.univ.biUnion (fun t => (B t).erase u)).Nonempty →
      Sol S c (Finset.univ.biUnion (fun t => (B t).erase u)) L') :
    Sol S c (Finset.univ.biUnion B) L := by
  classical
  set R := Finset.univ.biUnion B with hR
  have hBR : ∀ t, B t ⊆ R := fun t v hv => Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, hv⟩
  have huR : u ∈ R := hBR t₀ hu
  set Y0 : Set V := ↑(B t₀) with hY0
  have huY0 : u ∈ Y0 := hu
  set p : Cst V → Bool := fun C => decide (C.Y ⊆ Y0) with hp
  set Lu := L.filter p with hLu
  set rest := L.filter (fun C => !p C) with hrest
  have hmemLu : ∀ C, C ∈ Lu ↔ C ∈ L ∧ C.Y ⊆ Y0 := by simp [Lu, p]
  have hmemrest : ∀ C, C ∈ rest ↔ C ∈ L ∧ ¬ C.Y ⊆ Y0 := by simp [rest, p]
  have hf1 : ∀ C ∈ L, u ∈ C.Y → C.Y ⊆ Y0 := by
    intro C hC huY
    obtain ⟨t, ht⟩ := hI.home C hC
    have := hpriv t (ht huY)
    subst this; exact ht
  have hLu_rep : ∀ C ∈ Lu, Rep S c C.φ C.W C.M Y0 := by
    intro C hC
    obtain ⟨hCL, hCY⟩ := (hmemLu C).mp hC
    exact (hI.rep C hCL).mono hCY fun v hv hvY =>
      Finset.disjoint_left.mp (hI.away C hCL) hv (hBR t₀ hvY)
  have hfold := Rep.fold (Rep.eqSelf (S := S) (c := c) huY0) Lu hLu_rep (hI.pw.filter p)
    (fun C _ => Finset.disjoint_empty_right _)
  have hnew := Rep.ex hfold huY0 (fun v hv hcv => hI.inj t₀ hv hu hcv)
  set new : Cst V := ⟨.ex (c u) (conjL Lu (.eq (c u) (c u))), insert u (wU Lu ∪ ∅),
    mS Lu + 0, Y0 \ {u}⟩ with hnewdef
  have hnewRep : Rep S c new.φ new.W new.M new.Y := hnew
  have hnewW : ∀ C ∈ Lu, C.W ⊆ new.W := fun C hC v hv =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (mem_wU.mpr ⟨C, hC, hv⟩))
  have hmS : mS L = new.M + mS rest := by
    simp only [new, add_zero]
    exact (mS_filter L p).symm
  have hR'eq : Finset.univ.biUnion (fun t => (B t).erase u) = R.erase u := by
    ext v; simp only [R, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨t, h1, h2⟩; exact ⟨h1, t, h2⟩
    · rintro ⟨h1, t, h2⟩; exact ⟨t, h1, h2⟩
  by_cases hR' : (Finset.univ.biUnion (fun t => (B t).erase u)).Nonempty
  · have hI' : Inv S c (fun t => (B t).erase u) (new :: rest) :=
      { inj := fun t => (hI.inj t).mono (by simp)
        rep := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · exact hnewRep
          · exact hI.rep C ((hmemrest C).mp hC).1
        pw := by
          refine List.pairwise_cons.mpr ⟨fun D hD => ?_, hI.pw.filter _⟩
          obtain ⟨hDL, hDY⟩ := (hmemrest D).mp hD
          rw [Finset.disjoint_left]
          intro v hv hvD
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Finset.disjoint_left.mp (hI.away D hDL) hvD huR
          · rw [Finset.union_empty] at hv
            obtain ⟨C, hC, hvC⟩ := mem_wU.mp hv
            obtain ⟨hCL, hCY⟩ := (hmemLu C).mp hC
            have hCD : C ≠ D := fun h => hDY (h ▸ hCY)
            have := @List.Pairwise.forall _ (fun C D : Cst V => Disjoint C.W D.W) L
              ⟨fun _ _ h => h.symm⟩ hI.pw C hCL D hDL hCD
            exact Finset.disjoint_left.mp this hvC hvD
        home := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC
          · refine ⟨t₀, ?_⟩
            intro v hv
            simp only [new, Set.mem_sdiff, Set.mem_singleton_iff] at hv
            simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
            exact hv
          · obtain ⟨hCL, hCY⟩ := (hmemrest C).mp hC
            obtain ⟨t, ht⟩ := hI.home C hCL
            refine ⟨t, fun v hv => ?_⟩
            simp only [Finset.coe_erase, Set.mem_sdiff, Set.mem_singleton_iff]
            refine ⟨ht hv, fun hvu => hCY (hf1 C hCL (hvu ▸ hv))⟩
        away := by
          intro C hC
          rw [hR'eq]
          rcases List.mem_cons.mp hC with rfl | hC
          · rw [Finset.disjoint_left]
            intro v hv hvR
            rcases Finset.mem_insert.mp hv with rfl | hv
            · exact (Finset.mem_erase.mp hvR).1 rfl
            · rw [Finset.union_empty] at hv
              obtain ⟨C, hC, hvC⟩ := mem_wU.mp hv
              exact Finset.disjoint_left.mp (hI.away C ((hmemLu C).mp hC).1) hvC
                (Finset.mem_of_mem_erase hvR)
          · exact Finset.disjoint_of_subset_right (Finset.erase_subset _ _)
              (hI.away C ((hmemrest C).mp hC).1) }
    obtain ⟨φ, W, hφ, hRW, hCW⟩ := hrec _ hI' hR'
    refine ⟨φ, W, ?_, ?_, ?_⟩
    · rw [hmS]
      simpa [mS] using hφ
    · intro v hv
      by_cases hvu : v = u
      · subst hvu; exact hCW new List.mem_cons_self (Finset.mem_insert_self _ _)
      · exact hRW (by rw [hR'eq]; exact Finset.mem_erase.mpr ⟨hvu, hv⟩)
    · intro C hC
      by_cases hCp : C.Y ⊆ Y0
      · exact (hnewW C ((hmemLu C).mpr ⟨hC, hCp⟩)).trans (hCW new List.mem_cons_self)
      · exact hCW C (List.mem_cons_of_mem _ ((hmemrest C).mpr ⟨hC, hCp⟩))
  · have hRu : ∀ v ∈ R, v = u := by
      intro v hv
      by_contra hvu
      apply hR'
      obtain ⟨t, -, hvt⟩ := Finset.mem_biUnion.mp hv
      exact ⟨v, Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ _, Finset.mem_erase.mpr ⟨hvu, hvt⟩⟩⟩
    have hall : ∀ C ∈ L, C.Y ⊆ Y0 := by
      intro C hC v hv
      obtain ⟨t, ht⟩ := hI.home C hC
      have := hRu v (hBR t (ht hv))
      subst this; exact huY0
    have hrest0 : rest = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro C hC
      exact ((hmemrest C).mp hC).2 (hall C ((hmemrest C).mp hC).1)
    have hY : Y0 \ {u} = ∅ := by
      ext v
      simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and, not_not]
      intro hv
      exact hRu v (hBR t₀ hv)
    refine ⟨new.φ, new.W, ?_, ?_, ?_⟩
    · rw [hmS, hrest0]
      have : mS ([] : List (Cst V)) = 0 := rfl
      rw [this, add_zero]
      have h2 := hnewRep
      simp only [new] at h2 ⊢
      rw [hY] at h2
      exact h2
    · intro v hv; rw [hRu v hv]; exact Finset.mem_insert_self _ _
    · intro C hC; exact hnewW C ((hmemLu C).mpr ⟨hC, hall C hC⟩)

lemma elim_main : ∀ n (N : Type) [Fintype N] (T : SimpleGraph N) (B : N → Finset V)
    (L : List (Cst V)), Fintype.card N + (Finset.univ.biUnion B).card = n → T.IsTree →
    BagPre T B → Inv S c B L → (Finset.univ.biUnion B).Nonempty →
    Sol S c (Finset.univ.biUnion B) L := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro N _ T B L hn hT hB hI hR
  by_cases hpriv : ∃ t₀ u, u ∈ B t₀ ∧ ∀ t, u ∈ B t → t = t₀
  · obtain ⟨t₀, u, hu, hp⟩ := hpriv
    apply elimStep hI hu hp
    intro L' hI' hR'
    have huR : u ∈ Finset.univ.biUnion B :=
      Finset.mem_biUnion.mpr ⟨t₀, Finset.mem_univ _, hu⟩
    have hR'eq : Finset.univ.biUnion (fun t => (B t).erase u) =
        (Finset.univ.biUnion B).erase u := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · rintro ⟨t, h1, h2⟩; exact ⟨h1, t, h2⟩
      · rintro ⟨h1, t, h2⟩; exact ⟨t, h1, h2⟩
    have hlt : Fintype.card N + (Finset.univ.biUnion (fun t => (B t).erase u)).card < n := by
      rw [hR'eq, Finset.card_erase_of_mem huR]
      have := Finset.card_pos.mpr hR
      omega
    exact ih _ hlt N T _ L' rfl hT (bagPre_erase hB u) hI' hR'
  · push Not at hpriv
    obtain ⟨v₀, hv₀⟩ := hR
    obtain ⟨t₁, -, hvt₁⟩ := Finset.mem_biUnion.mp hv₀
    have hnt : Nontrivial N := by
      obtain ⟨t₂, -, ht⟩ := hpriv t₁ v₀ hvt₁
      exact ⟨⟨t₂, t₁, ht⟩⟩
    obtain ⟨ℓ, hdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
    have hconn := hT.connected.induce_compl_singleton_of_degree_eq_one hdeg
    obtain ⟨p, hℓp, hpu⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
    have hp : ∀ q, T.Adj ℓ q → q = p := hpu
    have hsub : (T.neighborSet ℓ).Subsingleton := fun a ha b hb =>
      (hp a ha).trans (hp b hb).symm
    have hpℓ : p ≠ ℓ := hℓp.ne.symm
    have hsubset : B ℓ ⊆ B p := by
      intro v hv
      by_contra hvp
      obtain ⟨t, hvt, htℓ⟩ := hpriv ℓ v hv
      exact htℓ (only_leaf hB hp hv hvp hvt)
    set N' := ↥({ℓ}ᶜ : Set N)
    set B' : N' → Finset V := fun x => B x.1 with hB'
    have hR'eq : Finset.univ.biUnion B' = Finset.univ.biUnion B := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x.1, hx⟩
      · rintro ⟨t, ht⟩
        by_cases htℓ : t = ℓ
        · subst htℓ; exact ⟨⟨p, hpℓ⟩, hsubset ht⟩
        · exact ⟨⟨t, htℓ⟩, ht⟩
    have hI' : Inv S c B' L :=
      { inj := fun x => hI.inj x.1
        rep := hI.rep
        pw := hI.pw
        home := by
          intro C hC
          obtain ⟨t, ht⟩ := hI.home C hC
          by_cases htℓ : t = ℓ
          · subst htℓ; exact ⟨⟨p, hpℓ⟩, ht.trans (Finset.coe_subset.mpr hsubset)⟩
          · exact ⟨⟨t, htℓ⟩, ht⟩
        away := by rw [hR'eq]; exact hI.away }
    have hcardN : Fintype.card N' < Fintype.card N := by
      refine Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
        (b := ℓ) ?_
      rintro ⟨x, hx⟩
      exact x.2 hx
    have hlt : Fintype.card N' + (Finset.univ.biUnion B').card < n := by
      rw [hR'eq]; omega
    have := ih _ hlt N' (T.induce ({ℓ}ᶜ : Set N)) B' L rfl ⟨hconn, hT.isAcyclic.induce _⟩
      (bagPre_removeLeaf hB hsub) hI' (by rw [hR'eq]; exact ⟨v₀, hv₀⟩)
    rwa [hR'eq] at this

end Elim

/-! ## Lemma 4.2 -/

section TWMain

open Lax228581.Treewidth

/-- The one-bag tree decomposition. -/
lemma hasTreewidthAtMost_card {V : Type} [Fintype V] (G : SimpleGraph V) :
    HasTreewidthAtMost G (Fintype.card V) := by
  let D : TreeDecomposition G :=
    { Node := Unit,
      tree := ⊥,
      isTree := SimpleGraph.IsTree.of_subsingleton,
      bag := fun _ => Finset.univ,
      vertex_mem_bag := fun v => ⟨(), Finset.mem_univ v⟩,
      edge_mem_bag := fun u v _ => ⟨(), Finset.mem_univ _, Finset.mem_univ _⟩,
      bag_indices_connected := fun v => by
        have : Nonempty ↥{i : Unit | v ∈ (Finset.univ : Finset V)} :=
          ⟨⟨(), Finset.mem_univ _⟩⟩
        exact SimpleGraph.IsTree.of_subsingleton.connected }
  refine ⟨D, fun _ => ?_⟩
  show (Finset.univ : Finset V).card ≤ Fintype.card V + 1
  rw [Finset.card_univ]
  exact Nat.le_succ _

lemma sum_singletons {V : Type} (l : List (Sym2 V)) :
    (l.map fun e => ({e} : Multiset (Sym2 V))).sum = (l : Multiset (Sym2 V)) := by
  induction l with
  | nil => rfl
  | cons e l ih => simp [ih, Multiset.singleton_add]

/--
---
conclusion: Lax382186.HomCountsAsFormulas.exists_pp_vars_le_tw
---
Elimination along a tree decomposition of width `tw(F)` whose bags are coloured
injectively with `tw(F) + 1` variables (greedily, leaf by leaf): repeatedly a vertex
occurring only in the bag of a leaf is quantified over the conjunction of the
constraints living in that bag, and leaves whose bags lie in their neighbour's bag are
removed. The value is computed by the general rules for partial homomorphism sums
(a direct argument; Lemma 2.6 is not used).
-/
theorem exists_pp_vars_le_tw {S : Type} [CommSemiring S] (F : Pattern) :
    ∃ φ : Formula, φ.IsPrimitivePositive ∧ φ.IsSentence ∧ φ.vars.card ≤ F.tw + 1 ∧
      ∀ G : SGraph S, φ.value G = hom F G := by
  classical
  have : Fintype F.V := Fintype.ofFinite _
  have hmem : HasTreewidthAtMost F.underlying F.tw := by
    unfold Pattern.tw treewidth
    exact Nat.sInf_mem (s := {w | HasTreewidthAtMost F.underlying w})
      ⟨_, hasTreewidthAtMost_card F.underlying⟩
  obtain ⟨D, hD⟩ := hmem
  have := D.nodeFintype
  have hB := bagPre_of_treeDecomposition D
  obtain ⟨c, hcb, hci⟩ := exists_colouring F.tw _ D.Node D.tree D.bag rfl D.isTree hB hD
  set L0 : List (Cst F.V) := F.edges.toList.map fun e => ⟨atom c e, ∅, {e}, {v | v ∈ e}⟩
    with hL0
  have hR : Finset.univ.biUnion D.bag = Finset.univ := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact D.vertex_mem_bag v
  have hI : Inv S c D.bag L0 :=
    { inj := hci
      rep := by
        intro C hC
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hC
        exact Rep.atom fun v hv => hv
      pw := by
        rw [hL0, List.pairwise_map]
        exact List.pairwise_of_forall fun _ _ => Finset.disjoint_empty_left _
      home := by
        intro C hC
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hC
        rw [Multiset.mem_toList] at he
        induction e using Sym2.ind with
        | _ x y =>
          by_cases hxy : x = y
          · subst hxy
            obtain ⟨t, ht⟩ := D.vertex_mem_bag x
            refine ⟨t, fun v hv => ?_⟩
            simp only [Set.mem_ofPred_eq, Sym2.mem_iff, or_self] at hv
            subst hv; exact ht
          · have hadj : F.underlying.Adj x y := by
              rw [Pattern.underlying, SimpleGraph.fromRel_adj]
              exact ⟨hxy, Or.inl he⟩
            obtain ⟨t, hx, hy⟩ := D.edge_mem_bag hadj
            refine ⟨t, fun v hv => ?_⟩
            simp only [Set.mem_ofPred_eq, Sym2.mem_iff] at hv
            rcases hv with rfl | rfl
            · exact hx
            · exact hy
      away := by
        intro C hC
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hC
        exact Finset.disjoint_empty_left _ }
  obtain ⟨φ, W, hφ, hRW, -⟩ := elim_main _ D.Node D.tree D.bag L0 rfl D.isTree hB hI
    (by rw [hR]; exact Finset.univ_nonempty)
  have hW : W = Finset.univ :=
    Finset.eq_univ_of_forall fun v => hRW (by rw [hR]; exact Finset.mem_univ v)
  have hmS : mS L0 = F.edges := by
    rw [hL0, mS, List.map_map]
    exact (sum_singletons F.edges.toList).trans (Multiset.coe_toList _)
  rw [hW, hmS] at hφ
  obtain ⟨hs, hv⟩ := hφ.sentence
  refine ⟨φ, hφ.pp, hs, ?_, fun G => by rw [hv G]; rfl⟩
  have hsub : φ.vars ⊆ Finset.range (F.tw + 1) := fun i hi => by
    obtain ⟨v, rfl⟩ := hφ.vars i hi
    exact Finset.mem_range.mpr (hcb v)
  simpa using Finset.card_le_card hsub

end TWMain

end Lax382186Proofs.HomCountsAsFormulas
