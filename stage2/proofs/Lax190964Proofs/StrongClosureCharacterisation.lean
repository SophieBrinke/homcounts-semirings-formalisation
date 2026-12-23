import Lax190964.StrongClosureCharacterisation

/-!
# Lemma 6.4: characterisation of the strong closure condition

The characterisation is pure bookkeeping with the closure conditions; the
only ingredient is that a surjective `h` lets every `S'`-graph be written as
`h(G)` (choose a preimage of every annotation; symmetry is inherited).

For the "moreover" part we use the paper's witness: the three-element chain
`S₃ = {0 < ε < 1}` (here `Fin 3`), the homomorphism `h : S₃ → 𝔹` with
`h(ε) = h(1) = 1`, and the query algorithm `(F, X)` with `F` a single edge
and `X = {0, ε}`. Over a lattice semiring, `hom(F, G)` is the supremum over
all maps of the meet of the edge annotations; for the single edge it is the
largest edge annotation of `G`.
-/

namespace Lax190964Proofs.StrongClosureCharacterisation

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax190964.LatticeSemirings Lax190964.GraphClasses Lax190964.QueryAlgorithms

/-! ### Lifting graphs along a map that splits `h` -/

/-- The `S`-graph obtained from an `S'`-graph by applying `g : S' → S` to
every annotation. -/
def liftGraph {S S' : Type} [CommSemiring S] [CommSemiring S'] (g : S' → S)
    (H : SGraph S') : SGraph S where
  V := H.V
  π u v := g (H.π u v)
  symm u v := by rw [H.symm]

theorem liftGraph_map {S S' : Type} [CommSemiring S] [CommSemiring S'] (h : S →+* S')
    (g : S' → S) (hg : ∀ b, h (g b) = b) (H : SGraph S') :
    (liftGraph g H).map h = H := by
  obtain ⟨V, π, symm⟩ := H
  simp only [SGraph.map, liftGraph, hg]

/-- Every `S'`-graph is the image of some `S`-graph if `h` is surjective. -/
theorem exists_map_eq {S S' : Type} [CommSemiring S] [CommSemiring S'] (h : S →+* S')
    (hs : Function.Surjective h) (H : SGraph S') : ∃ G : SGraph S, G.map h = H :=
  ⟨liftGraph (Function.surjInv hs) H, liftGraph_map h _ (Function.surjInv_eq hs) H⟩

/-! ### The characterisation -/

/--
---
conclusion: Lax190964.StrongClosureCharacterisation.strongClosure_iff
---
Strong closure gives (b) since preimages of the same graph are `∼_h`-related,
and (a) by lifting `≡^{S'}`-equivalent graphs along the surjection `h`;
conversely (a) puts `h(G')` into `h(𝒞)` and (b) pulls `G'` back into `𝒞`.
-/
theorem strongClosure_iff {S S' : Type} [CommSemiring S] [Nontrivial S]
    [CommSemiring S'] [Nontrivial S'] (h : S →+* S') (hs : Function.Surjective h)
    (C : Set (SGraph S)) :
    StrongClosure h C ↔
      WeakClosure h C ∧ ∀ H ∈ image h C, ∀ G : SGraph S, G.map h = H → G ∈ C := by
  constructor
  · intro hC
    refine ⟨?_, ?_⟩
    · rintro _ H ⟨G, hG, rfl⟩ hGH
      obtain ⟨K, rfl⟩ := exists_map_eq h hs H
      exact ⟨K, hC G K hG hGH, rfl⟩
    · rintro _ ⟨G₀, hG₀, rfl⟩ G hG
      exact hC G₀ G hG₀ (fun F _ => by rw [hG])
  · rintro ⟨hW, hB⟩ G G' hG hGG'
    exact hB _ (hW _ _ ⟨G, hG, rfl⟩ hGG') G' rfl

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

end Lattice

/-! ### The witness -/

/-- The single (non-looping) edge. -/
def edge : Pattern where
  V := Fin 2
  edges := {s((0 : Fin 2), 1)}

theorem edge_mem : (s((0 : Fin 2), (1 : Fin 2)) : Sym2 (Fin 2)) ∈ edge.edges :=
  Multiset.mem_singleton_self _

theorem edge_connected : edge.Connected := by
  have hadj : edge.underlying.Adj (0 : Fin 2) (1 : Fin 2) := by
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨(by decide : (0 : Fin 2) ≠ 1), Or.inl edge_mem⟩
  refine ⟨fun u v => ?_⟩
  have h0 : ∀ w : Fin 2, edge.underlying.Reachable (0 : Fin 2) w := by
    intro w
    fin_cases w
    · exact SimpleGraph.Reachable.refl _
    · exact hadj.reachable
  exact (h0 u).symm.trans (h0 v)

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

/-- A splitting of `h`: `0 ↦ 0`, `1 ↦ ε`. -/
def liftFun (b : Bool) : Fin 3 := cond b 1 0

theorem hS₃_liftFun (b : Boolean) : hS₃ (liftFun b) = b := by
  show hFun (liftFun b) = b
  cases b <;> rfl

theorem hS₃_surjective : Function.Surjective hS₃ :=
  fun b => ⟨liftFun b, hS₃_liftFun b⟩

/-- The query algorithm `(F, {0, ε})` with `F` a single edge. -/
def edgeAlgorithm : QueryAlgorithm S₃ where
  k := 1
  pos := Nat.one_pos
  F := fun _ => edge
  connected := fun _ => edge_connected
  X := {t | t 0 ≠ ⊤}

/-- An edge with annotation `a` (no loops). -/
def edgeGraph (a : S₃) : SGraph S₃ where
  V := Fin 2
  π u v := if u = v then ⊥ else a
  symm u v := by simp only [eq_comm]

theorem edgeGraph_π_le (a : S₃) (u v : Fin 2) : (edgeGraph a).π u v ≤ a := by
  show (if u = v then ⊥ else a) ≤ a
  split_ifs
  · exact bot_le
  · exact le_rfl

theorem hom_edgeGraph (a : S₃) : hom edge (edgeGraph a) = a := by
  apply le_antisymm
  · rw [hom_le_iff]
    intro f
    refine (mapValue_le_of_mem f edge_mem).trans ?_
    exact edgeGraph_π_le a _ _
  · refine le_trans ?_ (mapValue_le_hom edge (edgeGraph a) id)
    refine le_prod fun y hy => ?_
    obtain ⟨e, he, rfl⟩ := Multiset.mem_map.1 hy
    rw [Multiset.mem_singleton.1 he]
    exact le_rfl

/--
---
conclusion: Lax190964.StrongClosureCharacterisation.exists_weakClosure_not_strongClosure
---
The paper's witness: `h : S₃ → 𝔹` with `h(ε) = h(1) = 1` and the class `𝒞`
recognised by `(edge, {0, ε})`. Every Boolean graph is `h` of its copy with
`1` replaced by `ε`, which lies in `𝒞`, so `h(𝒞)` is everything; but the
`ε`-edge lies in `𝒞` while the `1`-edge, with the same image, does not.
-/
theorem exists_weakClosure_not_strongClosure :
    ∃ (L L' : Type) (_ : DistribLattice L) (_ : BoundedOrder L) (_ : Nontrivial L)
      (_ : DistribLattice L') (_ : BoundedOrder L') (_ : Nontrivial L')
      (h : LatticeSemiring L →+* LatticeSemiring L')
      (A : QueryAlgorithm (LatticeSemiring L)),
      Function.Surjective h ∧ WeakClosure h A.Class ∧ ¬ StrongClosure h A.Class := by
  refine ⟨Fin 3, Bool, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hS₃, edgeAlgorithm, hS₃_surjective, ?_, ?_⟩
  · -- `h(𝒞)` contains every Boolean graph.
    intro _ H _ _
    refine ⟨liftGraph (S := S₃) (S' := Boolean) liftFun H, ?_, liftGraph_map (S' := Boolean) hS₃ liftFun hS₃_liftFun H⟩
    show hom edge (liftGraph (S := S₃) (S' := Boolean) liftFun H) ≠ ⊤
    intro htop
    have hle : hom edge (liftGraph (S := S₃) (S' := Boolean) liftFun H) ≤ ε := by
      rw [hom_le_iff]
      intro f
      refine (mapValue_le_of_mem f edge_mem).trans ?_
      show liftFun (H.π (f (0 : Fin 2)) (f (1 : Fin 2))) ≤ (1 : Fin 3)
      cases H.π (f (0 : Fin 2)) (f (1 : Fin 2)) <;> decide
    rw [htop] at hle
    exact absurd hle (by decide : ¬ ((2 : Fin 3) ≤ 1))
  · -- The `ε`-edge is in `𝒞`, the `1`-edge is not, but they have the same image.
    intro hC
    have hmap : (edgeGraph ε).map hS₃ = (edgeGraph ⊤).map hS₃ := by
      simp only [SGraph.map, edgeGraph]
      congr 1
      funext u v
      split_ifs
      · rfl
      · rfl
    have hε : edgeGraph ε ∈ edgeAlgorithm.Class := by
      show hom edge (edgeGraph ε) ≠ ⊤
      rw [hom_edgeGraph]
      show (1 : Fin 3) ≠ 2
      decide
    have h1 := hC (edgeGraph ε) (edgeGraph ⊤) hε (fun F _ => by rw [hmap])
    exact h1 (hom_edgeGraph ⊤)

end Lax190964Proofs.StrongClosureCharacterisation
