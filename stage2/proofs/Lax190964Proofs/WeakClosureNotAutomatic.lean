import Lax190964.WeakClosureNotAutomatic
import Mathlib.Data.Fin.VecNotation

/-!
# Example 6.5: definability by a query algorithm does not imply weak closure

The paper's witness: the three-element chain `S₃ = {0 < ε < 1}` (here
`Fin 3`), `h : S₃ → 𝔹` with `h(ε) = h(1) = 1`, and the query algorithm
`((C₃, C₅), {(ε, 1)})` with `C₃` a triangle and `C₅` a `5`-cycle.

* `G = ` (triangle with `ε`-edges) `⊔` (`5`-cycle with `1`-edges) is accepted,
  so the algorithm is reduced and `h(G) ∈ h(𝒞)`.
* `h(G)` and the Boolean triangle `K` map homomorphically into each other
  (the `5`-cycle is `3`-colourable), so `h(G) ≡^𝔹 K`.
* Every preimage `G'` of `K` has loop-free vertex set `Fin 3`; every closed
  walk of length `5` in `K` uses all three edges, so
  `hom(C₅, G') ≤ hom(C₃, G')`, and `G'` cannot have counts `(ε, 1)`.

Over a lattice semiring, `hom(F, G)` is the supremum over all maps of the
meet of the edge annotations; the helper lemmas below make this usable.
-/

namespace Lax190964Proofs.WeakClosureNotAutomatic

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-! ### Homomorphism counts over lattice semirings -/

section Lattice

variable {L : Type} [DistribLattice L] [BoundedOrder L]

theorem sum_eq_sup {ι : Type} (s : Finset ι) (g : ι → LatticeSemiring L) :
    ∑ i ∈ s, g i = s.sup g := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sup_insert, ih]; rfl

theorem hom_le_iff (F : Pattern) (G : SGraph (LatticeSemiring L)) (a : LatticeSemiring L) :
    hom F G ≤ a ↔ ∀ f : F.V → G.V, mapValue F G f ≤ a := by
  classical
  have := Fintype.ofFinite F.V
  have := Fintype.ofFinite G.V
  rw [hom, finsum_eq_sum_of_fintype, sum_eq_sup, Finset.sup_le_iff]
  simp

theorem mapValue_le_hom (F : Pattern) (G : SGraph (LatticeSemiring L)) (f : F.V → G.V) :
    mapValue F G f ≤ hom F G :=
  (hom_le_iff F G _).1 le_rfl f

theorem prod_le_of_mem {s : Multiset (LatticeSemiring L)} {x : LatticeSemiring L}
    (hx : x ∈ s) : s.prod ≤ x := by
  induction s using Multiset.induction_on with
  | empty => simp at hx
  | cons a s ih =>
    rw [Multiset.prod_cons]
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact inf_le_left
    · exact inf_le_right.trans (ih hx)

theorem le_prod {s : Multiset (LatticeSemiring L)} {x : LatticeSemiring L}
    (hx : ∀ y ∈ s, x ≤ y) : x ≤ s.prod := by
  induction s using Multiset.induction_on with
  | empty => exact le_top
  | cons a s ih =>
    rw [Multiset.prod_cons]
    exact le_inf (hx a (Multiset.mem_cons_self _ _))
      (ih fun y hy => hx y (Multiset.mem_cons_of_mem hy))

/-- The value of a map is at most the annotation of the image of any edge. -/
theorem mapValue_le_of_mem {F : Pattern} {G : SGraph (LatticeSemiring L)} (f : F.V → G.V)
    {u v : F.V} (huv : s(u, v) ∈ F.edges) : mapValue F G f ≤ G.π (f u) (f v) :=
  prod_le_of_mem (Multiset.mem_map.2 ⟨_, huv, rfl⟩)

/-- The value of a map is at least `x` if every edge is mapped to an
annotation at least `x`. -/
theorem le_mapValue {F : Pattern} {G : SGraph (LatticeSemiring L)} (f : F.V → G.V)
    {x : LatticeSemiring L} (hx : ∀ u v, s(u, v) ∈ F.edges → x ≤ G.π (f u) (f v)) :
    x ≤ mapValue F G f := by
  refine le_prod fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
  induction e using Sym2.ind with
  | h u v => exact hx u v he

/-- A map `g` of vertices that does not decrease annotations does not
decrease homomorphism counts. -/
theorem hom_le_hom {G H : SGraph (LatticeSemiring L)} (g : G.V → H.V)
    (hg : ∀ u v, G.π u v ≤ H.π (g u) (g v)) (F : Pattern) : hom F G ≤ hom F H := by
  rw [hom_le_iff]
  intro f
  refine le_trans ?_ (mapValue_le_hom F H (g ∘ f))
  exact le_mapValue _ fun u v huv => (mapValue_le_of_mem f huv).trans (hg _ _)

end Lattice

/-! ### Cycles -/

/-- The cycle on `Fin n`, with edges `{i, i + 1}`. -/
def cycle (n : ℕ) [NeZero n] : Pattern where
  V := Fin n
  edges := (Finset.univ : Finset (Fin n)).val.map fun i => s(i, i + 1)

theorem cycle_mem {n : ℕ} [NeZero n] (i : Fin n) :
    (s(i, i + 1) : Sym2 (Fin n)) ∈ (cycle n).edges :=
  Multiset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩

theorem cycle_edge {n : ℕ} [NeZero n] {u v : Fin n} (h : s(u, v) ∈ (cycle n).edges) :
    ∃ i : Fin n, u = i ∧ v = i + 1 ∨ u = i + 1 ∧ v = i := by
  have h' : s(u, v) ∈ (Finset.univ : Finset (Fin n)).val.map fun i => s(i, i + 1) := h
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h'
  exact ⟨i, by rcases Sym2.eq_iff.1 hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all⟩

theorem cycle_connected (n : ℕ) [NeZero n] : (cycle n).Connected := by
  have hreach : ∀ k (hk : k < n),
      (cycle n).underlying.Reachable (0 : Fin n) (⟨k, hk⟩ : Fin n) := by
    intro k
    induction k with
    | zero => intro hk; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hsucc : (⟨k, by omega⟩ : Fin n) + 1 = ⟨k + 1, hk⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
      have hadj : (cycle n).underlying.Adj (⟨k, by omega⟩ : Fin n) ⟨k + 1, hk⟩ := by
        refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨?_, Or.inl ?_⟩
        · exact Fin.ne_of_val_ne (Nat.succ_ne_self k).symm
        · rw [← hsucc]; exact cycle_mem _
      exact (ih (by omega)).trans hadj.reachable
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin n, (cycle n).underlying.Reachable (0 : Fin n) w :=
    fun w => hreach w.1 w.2
  exact (h0 u).symm.trans (h0 v)

/-! ### The semirings and the homomorphism -/

/-- The three-element chain `S₃ = {0 < ε < 1}`. -/
abbrev S₃ : Type := LatticeSemiring (Fin 3)

/-- The middle element `ε` of `S₃`. -/
def ε : S₃ := (1 : Fin 3)

/-- The underlying function of `h : S₃ → 𝔹`: `0 ↦ 0`, `ε, 1 ↦ 1`. -/
def hFun (x : Fin 3) : Bool := decide (x ≠ 0)

/-- The homomorphism `h : S₃ → 𝔹` with `h(ε) = h(1) = 1`. -/
def hS₃ : S₃ →+* Boolean where
  toFun := hFun
  map_zero' := rfl
  map_one' := rfl
  map_add' := by
    show ∀ x y : Fin 3, hFun (x ⊔ y) = (hFun x || hFun y)
    decide
  map_mul' := by
    show ∀ x y : Fin 3, hFun (x ⊓ y) = (hFun x && hFun y)
    decide

theorem hS₃_surjective : Function.Surjective hS₃ := by
  intro b
  cases b
  · exact ⟨(0 : Fin 3), rfl⟩
  · exact ⟨(2 : Fin 3), rfl⟩

/-! ### The query algorithm -/

/-- The `S₃`-query algorithm `((C₃, C₅), {(ε, 1)})`. -/
def algorithm : QueryAlgorithm S₃ where
  k := 2
  pos := Nat.two_pos
  F := ![cycle 3, cycle 5]
  connected := by
    intro i
    fin_cases i
    · exact cycle_connected 3
    · exact cycle_connected 5
  X := {t | t 0 = ε ∧ t 1 = ⊤}

theorem mem_class_iff (G : SGraph S₃) :
    G ∈ algorithm.Class ↔ hom (cycle 3) G = ε ∧ hom (cycle 5) G = ⊤ :=
  Iff.rfl

/-! ### The accepted graph `G` -/

/-- Adjacency in the `5`-cycle. -/
def adj5 (x y : Fin 5) : Prop := y = x + 1 ∨ x = y + 1

instance : DecidableRel adj5 := fun _ _ => by unfold adj5; infer_instance

/-- The annotation of `G`: the triangle on `Fin 3` with `ε`-edges and the
`5`-cycle on `Fin 5` with `1`-edges, disjoint. -/
def πG : Fin 3 ⊕ Fin 5 → Fin 3 ⊕ Fin 5 → Fin 3
  | .inl x, .inl y => if x = y then 0 else 1
  | .inr x, .inr y => if adj5 x y then 2 else 0
  | _, _ => 0

theorem πG_symm : ∀ u v, πG u v = πG v u := by decide

/-- The disjoint union of an `ε`-triangle and a `1`-annotated `5`-cycle. -/
def G : SGraph S₃ where
  V := Fin 3 ⊕ Fin 5
  π u v := πG u v
  symm := πG_symm

/-- No three vertices of `G` span three `1`-edges (no triangle in `C₅`). -/
theorem πG_triangle : ∀ a b c : Fin 3 ⊕ Fin 5, πG a b ≤ 1 ∨ πG b c ≤ 1 ∨ πG c a ≤ 1 := by
  decide

/-- The triangle edges of `G` carry `ε`. -/
theorem πG_triangle_edge : ∀ i : Fin 3,
    (1 : Fin 3) ≤ πG (.inl i) (.inl (i + 1)) ∧ (1 : Fin 3) ≤ πG (.inl (i + 1)) (.inl i) := by
  decide

/-- The `5`-cycle edges of `G` carry `1`. -/
theorem πG_cycle_edge : ∀ i : Fin 5,
    (2 : Fin 3) ≤ πG (.inr i) (.inr (i + 1)) ∧ (2 : Fin 3) ≤ πG (.inr (i + 1)) (.inr i) := by
  decide

theorem hom_cycle3_G : hom (cycle 3) G = ε := by
  apply le_antisymm
  · rw [hom_le_iff]
    intro f
    rcases πG_triangle (f (0 : Fin 3)) (f (1 : Fin 3)) (f (2 : Fin 3)) with h | h | h
    · exact (mapValue_le_of_mem f (cycle_mem (0 : Fin 3))).trans h
    · exact (mapValue_le_of_mem f (cycle_mem (1 : Fin 3))).trans h
    · exact (mapValue_le_of_mem f (cycle_mem (2 : Fin 3))).trans h
  · refine le_trans ?_ (mapValue_le_hom (cycle 3) G (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 5))
    refine le_mapValue _ fun u v huv => ?_
    obtain ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := cycle_edge huv
    · rw [hu, hv]; exact (πG_triangle_edge i).1
    · rw [hu, hv]; exact (πG_triangle_edge i).2

theorem hom_cycle5_G : hom (cycle 5) G = ⊤ := by
  refine le_antisymm le_top (le_trans ?_ (mapValue_le_hom (cycle 5) G
    (Sum.inr : Fin 5 → Fin 3 ⊕ Fin 5)))
  refine le_mapValue _ fun u v huv => ?_
  obtain ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := cycle_edge huv
  · rw [hu, hv]; exact (πG_cycle_edge i).1
  · rw [hu, hv]; exact (πG_cycle_edge i).2

theorem G_mem : G ∈ algorithm.Class :=
  (mem_class_iff G).2 ⟨hom_cycle3_G, hom_cycle5_G⟩

theorem algorithm_reduced : algorithm.Reduced := by
  rintro t ⟨h0, h1⟩
  refine ⟨G, funext fun i => ?_⟩
  fin_cases i
  · exact (hom_cycle3_G : hom (cycle 3) G = ε).trans h0.symm
  · exact (hom_cycle5_G : hom (cycle 5) G = ⊤).trans h1.symm

/-! ### `h(G)` is homomorphically equivalent to the Boolean triangle -/

/-- The Boolean triangle `K`. -/
def K : SGraph Boolean where
  V := Fin 3
  π u v := decide (u ≠ v)
  symm u v := by
    show decide (u ≠ v) = decide (v ≠ u)
    exact decide_eq_decide.2 ne_comm

/-- A `3`-colouring of `G`, i.e. a homomorphism `h(G) → K`. -/
def colour : Fin 3 ⊕ Fin 5 → Fin 3
  | .inl x => x
  | .inr y => ![0, 1, 0, 1, 2] y

theorem homEquiv_map_G_K : HomEquiv Boolean (G.map hS₃) K := by
  intro F _
  apply le_antisymm
  · refine hom_le_hom (G := G.map hS₃) (H := K) colour ?_ F
    show ∀ u v : Fin 3 ⊕ Fin 5, hFun (πG u v) ≤ decide (colour u ≠ colour v)
    decide
  · refine hom_le_hom (G := K) (H := G.map hS₃) (Sum.inl : Fin 3 → Fin 3 ⊕ Fin 5) ?_ F
    show ∀ u v : Fin 3, decide (u ≠ v) ≤ hFun (πG (.inl u) (.inl v))
    decide

/-! ### `K` is not the image of an accepted graph -/

/-- Every closed walk of length `5` in the triangle either stays at a vertex
for one step or uses every edge `{j, j + 1}`. -/
theorem closedWalk5 : ∀ a b c d e : Fin 3, ∀ j : Fin 3, ∃ i : Fin 5,
    ![a, b, c, d, e] i = ![a, b, c, d, e] (i + 1) ∨
      (![a, b, c, d, e] i = j ∧ ![a, b, c, d, e] (i + 1) = j + 1) ∨
      (![a, b, c, d, e] i = j + 1 ∧ ![a, b, c, d, e] (i + 1) = j) := by
  decide

theorem hS₃_eq_false {x : S₃} (hx : hS₃ x = false) : x = ⊥ := by
  revert x hx
  show ∀ x : Fin 3, hFun x = false → x = 0
  decide

/-- If an `S₃`-graph on `Fin 3` has no loops, then `hom(C₅, G') ≤ hom(C₃, G')`. -/
theorem hom_cycle5_le_hom_cycle3 [Finite (Fin 3)] [Nonempty (Fin 3)]
    (π : Fin 3 → Fin 3 → S₃) (symm : ∀ u v, π u v = π v u) (hloop : ∀ u, π u u = ⊥) :
    hom (cycle 5) (SGraph.mk (Fin 3) π symm) ≤ hom (cycle 3) (SGraph.mk (Fin 3) π symm) := by
  rw [hom_le_iff]
  refine fun (f : Fin 5 → Fin 3) => le_trans ?_
    (mapValue_le_hom (cycle 3) (SGraph.mk (Fin 3) π symm) (id : Fin 3 → Fin 3))
  -- It suffices to bound the value of `f` by the annotation of each `{j, j + 1}`.
  have key : ∀ j : Fin 3, mapValue (cycle 5) (SGraph.mk (Fin 3) π symm) f ≤ π j (j + 1) := by
    intro j
    have hf : ∀ i : Fin 5, ![f 0, f 1, f 2, f 3, f 4] i = f i := by
      intro i; fin_cases i <;> rfl
    obtain ⟨i, hi⟩ := closedWalk5 (f 0) (f 1) (f 2) (f 3) (f 4) j
    simp only [hf] at hi
    refine (mapValue_le_of_mem (G := SGraph.mk (Fin 3) π symm) f (cycle_mem i)).trans ?_
    show π (f i) (f (i + 1)) ≤ π j (j + 1)
    rcases hi with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h, hloop]; exact bot_le
    · rw [h1, h2]
    · rw [h1, h2, symm]
  refine le_mapValue _ fun u v huv => ?_
  obtain ⟨j, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := cycle_edge huv
  · rw [hu, hv]; exact key j
  · rw [hu, hv]
    show _ ≤ π (j + 1) j
    rw [symm]; exact key j

theorem K_not_mem_image : K ∉ image hS₃ algorithm.Class := by
  rintro ⟨⟨V, π, symm⟩, hG', hmap⟩
  unfold SGraph.map K at hmap
  obtain ⟨hV, hπ⟩ := SGraph.mk.inj hmap
  subst hV
  have hπ' := eq_of_heq hπ
  have hloop : ∀ u : Fin 3, π u u = ⊥ := by
    intro u
    have h1 : hS₃ (π u u) = decide (u ≠ u) := congrFun (congrFun hπ' u) u
    exact hS₃_eq_false (h1.trans (decide_eq_false (not_not.2 rfl)))
  obtain ⟨h3, h5⟩ := (mem_class_iff _).1 hG'
  have hle := hom_cycle5_le_hom_cycle3 π symm hloop
  rw [h3, h5] at hle
  exact absurd hle (by decide : ¬ ((2 : Fin 3) ≤ 1))

/--
---
conclusion: Lax190964.WeakClosureNotAutomatic.exists_not_weakClosure
---
The paper's witness `h : S₃ → 𝔹` with `h(ε) = 1` and the reduced algorithm
`((C₃, C₅), {(ε, 1)})`: the `ε`-triangle plus `1`-annotated `5`-cycle is
accepted, its image is `≡^𝔹` to the Boolean triangle `K`, but every preimage
of `K` has `hom(C₅, ·) ≤ hom(C₃, ·)` and is rejected, so `K ∉ h(𝒞)`.
-/
theorem exists_not_weakClosure :
    ∃ (L L' : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (_ : Nontrivial L)
      (_ : DistribLattice L') (_ : BoundedOrder L') (_ : Nontrivial L')
      (h : LatticeSemiring L →+* LatticeSemiring L')
      (A : QueryAlgorithm (LatticeSemiring L)),
      Function.Surjective h ∧ A.Reduced ∧ ¬ WeakClosure h A.Class := by
  refine ⟨Fin 3, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hS₃, algorithm, hS₃_surjective, algorithm_reduced, ?_⟩
  intro hW
  exact K_not_mem_image (hW _ _ ⟨G, G_mem, rfl⟩ homEquiv_map_G_K)

end Lax190964Proofs.WeakClosureNotAutomatic
