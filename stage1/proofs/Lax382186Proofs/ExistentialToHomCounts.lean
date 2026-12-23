import Lax382186.ExistentialToHomCounts
import Lax382186.GluingProducts
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

/-!
Proof of Lemma 4.5 (existential sentences, possibly with disequality atoms,
are `ℤ`-combinations of homomorphism counts from `T^k_q`, after embedding
into a ring).

The paper's induction (proof of Lemma 4.4 plus the disequality base case of
Lemma 4.5) runs over subformulas with free variables and labelled patterns,
so the (sentence-only) axiom of Lemma 4.4 cannot be used; the labelled
induction is carried out here. Each subformula `ψ` is represented, for every
*context* `C ⊆ vars φ` of variables containing its free variables, by a
combination of patterns labelled by the variables in `C`. Contexts are moved
with the `extend` rule; `∃ xᵢ` enlarges the context by `i`, renames `i` to
the label `none`, forgets it, and extends back.
-/

namespace Lax382186Proofs.ExistentialToHomCounts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts
  Lax382186.FirstOrderLogic Lax382186.ConstructionTrees Lax382186.SemiringProperties

section Counts

variable {S : Type} [CommSemiring S]

/-- The maps `V(F) → V(G)` sending the vertex labelled `l` to `b l`. -/
abbrev Resp {L : Type} (F : LabelledPattern L) (G : SGraph S) (b : L → G.V) : Type :=
  {f : F.V → G.V // ∀ l, f (F.label l) = b l}

/-- The labelled count as a sum over the label-respecting maps. -/
theorem homLabelled_eq_finsum {L : Type} (F : LabelledPattern L) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F G b = ∑ᶠ f : Resp F G b, mapValue F.toPattern G f.1 :=
  (finsum_subtype_eq_finsum_cond (f := fun f => mapValue F.toPattern G f) _).symm

/-! ### Extension of a labelled pattern along an injective map of labels -/

open Classical in
/-- Rename the labels along `e` and add one fresh isolated vertex for each
label outside the range of `e`. -/
noncomputable def ext {L L' : Type} [Finite L'] (F : LabelledPattern L) (e : L → L') :
    LabelledPattern L' where
  V := F.V ⊕ {l' : L' // l' ∉ Set.range e}
  edges := F.edges.map (Sym2.map Sum.inl)
  label l' := if h : l' ∈ Set.range e then Sum.inl (F.label h.choose) else Sum.inr ⟨l', h⟩

theorem ext_label_e {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (he : Function.Injective e) (l : L) : (ext F e).label (e l) = Sum.inl (F.label l) := by
  have h : e l ∈ Set.range e := ⟨l, rfl⟩
  simp only [ext, dif_pos h]
  rw [he h.choose_spec]

theorem ext_label_new {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    {l' : L'} (h : l' ∉ Set.range e) : (ext F e).label l' = Sum.inr ⟨l', h⟩ := by
  simp only [ext, dif_neg h]

theorem constructible_ext {k q : ℕ} {L L' : Type} [Fintype L'] {F : LabelledPattern L}
    {e : L → L'} (he : Function.Injective e) (hc : Fintype.card L' ≤ k)
    (hF : Constructible k q F) : Constructible k q (ext F e) := by
  refine Constructible.extend (ext F e) e Sum.inl hc he Sum.inl_injective rfl
    (ext_label_e F he) ?_ ?_ hF
  · rintro (x | ⟨l', hl'⟩) hv
    · exact absurd ⟨x, rfl⟩ hv
    · exact ⟨l', hl', ext_label_new F hl'⟩
  · intro l hl
    rw [ext_label_new F hl]
    rintro ⟨x, hx⟩
    cases hx

theorem mapValue_ext {L L' : Type} [Finite L'] (F : LabelledPattern L) (e : L → L')
    (G : SGraph S) (g : (ext F e).V → G.V) :
    mapValue (ext F e).toPattern G g = mapValue F.toPattern G (g ∘ Sum.inl) := by
  simp only [mapValue, ext, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun x _ => ?_
  induction x using Sym2.ind
  rfl

/-- Label-respecting maps of the extension are those of `F`. -/
noncomputable def extEquiv {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (he : Function.Injective e) (G : SGraph S) (b : L' → G.V) :
    Resp (ext F e) G b ≃ Resp F G (b ∘ e) where
  toFun g := ⟨g.1 ∘ Sum.inl, fun l => by
    have := g.2 (e l)
    rwa [ext_label_e F he] at this⟩
  invFun f := ⟨Sum.elim f.1 (fun n => b n.1), fun l' => by
    by_cases h : l' ∈ Set.range e
    · obtain ⟨l, rfl⟩ := h
      rw [ext_label_e F he]
      exact f.2 l
    · rw [ext_label_new F h]
      rfl⟩
  left_inv g := by
    apply Subtype.ext
    funext x
    rcases x with x | ⟨l', hl'⟩
    · rfl
    · have := g.2 l'
      rw [ext_label_new F hl'] at this
      exact this.symm
  right_inv f := rfl

theorem homLabelled_ext {L L' : Type} [Finite L'] (F : LabelledPattern L) {e : L → L'}
    (he : Function.Injective e) (G : SGraph S) (b : L' → G.V) :
    homLabelled (ext F e) G b = homLabelled F G (b ∘ e) := by
  rw [homLabelled_eq_finsum, homLabelled_eq_finsum,
    ← finsum_comp_equiv (extEquiv F he G b).symm]
  refine finsum_congr fun f => ?_
  rw [mapValue_ext]
  rfl

/-! ### Removing a label -/

/-- Label-respecting maps of `F.forget` are pairs of a vertex `v` (the image
of the removed label) and a map respecting all labels of `F`. -/
def forgetEquiv {L : Type} (F : LabelledPattern (Option L)) (G : SGraph S) (b : L → G.V) :
    Resp F.forget G b ≃ Σ v : G.V, Resp F G (fun o => o.elim v b) where
  toFun g := ⟨g.1 (F.label none), ⟨g.1, by
    rintro (_ | l)
    · rfl
    · exact g.2 l⟩⟩
  invFun x := ⟨x.2.1, fun l => x.2.2 (some l)⟩
  left_inv g := rfl
  right_inv x := by
    obtain ⟨v, f, hf⟩ := x
    exact Sigma.subtype_ext (hf none) rfl

theorem homLabelled_forget {L : Type} (F : LabelledPattern (Option L)) (G : SGraph S)
    (b : L → G.V) :
    homLabelled F.forget G b = ∑ᶠ v : G.V, homLabelled F G (fun o => o.elim v b) := by
  classical
  let : Fintype G.V := Fintype.ofFinite _
  let : ∀ v : G.V, Fintype (Resp F G (fun o => o.elim v b)) := fun _ => Fintype.ofFinite _
  let : Fintype (Resp F.forget G b) := Fintype.ofFinite _
  simp only [homLabelled_eq_finsum, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_equiv (forgetEquiv F G b) _ (fun x => mapValue F.toPattern G x.2.1)
    (fun _ => rfl)).trans (Fintype.sum_sigma _)

/-! ### Small patterns for the atoms -/

/-- The label set `{i, j}`. -/
abbrev Two (i j : ℕ) : Type := {x : ℕ // x ∈ ({i, j} : Finset ℕ)}

/-- The pattern on the vertex set `{i, j}`, labelled by the identity, with the
given edges. -/
def disc (i j : ℕ) (E : Multiset (Sym2 (Two i j))) : LabelledPattern (Two i j) where
  V := Two i j
  nonempty := ⟨⟨i, by simp⟩⟩
  edges := E
  label := id

/-- One vertex carrying both labels `i` and `j`. -/
def point (i j : ℕ) : LabelledPattern (Two i j) where
  V := Unit
  edges := 0
  label := fun _ => ()

theorem homLabelled_disc (i j : ℕ) (E : Multiset (Sym2 (Two i j))) (G : SGraph S)
    (b : Two i j → G.V) :
    homLabelled (disc i j E) G b = mapValue (disc i j E).toPattern G b := by
  rw [homLabelled_eq_finsum]
  let : Unique (Resp (disc i j E) G b) :=
    { default := ⟨b, fun _ => rfl⟩
      uniq := fun f => Subtype.ext (funext fun l => f.2 l) }
  rw [finsum_unique]
  rfl

open Classical in
theorem homLabelled_point (i j : ℕ) (G : SGraph S) (a : ℕ → G.V) :
    homLabelled (point i j) G (fun x => a x.1) = if a i = a j then 1 else 0 := by
  rw [homLabelled_eq_finsum]
  split_ifs with h
  · have : Unique (Resp (point i j) G (fun x => a x.1)) :=
      { default := ⟨fun _ => a i, by
          rintro ⟨l, hl⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hl
          rcases hl with rfl | rfl
          · rfl
          · exact h⟩
        uniq := fun f => Subtype.ext (funext fun u => (f.2 ⟨i, by simp⟩).trans rfl) }
    rw [finsum_unique]
    simp [mapValue, point]
  · have : IsEmpty (Resp (point i j) G (fun x => a x.1)) :=
      ⟨fun f => h ((f.2 ⟨i, by simp⟩).symm.trans (f.2 ⟨j, by simp⟩))⟩
    exact finsum_of_isEmpty _

end Counts

/-! ### Monotonicity in the elimination depth -/

theorem constructible_mono {k : ℕ} {q : ℕ} {L : Type} {F : LabelledPattern L}
    (h : Constructible k q F) : ∀ {q'}, q ≤ q' → Constructible k q' F := by
  induction h with
  | leaf F hc hs => intro q' _; exact .leaf F hc hs
  | glue _ _ ih1 ih2 => intro q' h; exact .glue (ih1 h) (ih2 h)
  | forget _ ih =>
    intro q' h
    obtain ⟨q'', rfl⟩ : ∃ q'', q' = q'' + 1 := ⟨q' - 1, by omega⟩
    exact .forget (ih (by omega))
  | extend F' e j hc he hj h1 h2 h3 h4 _ ih =>
    intro q' h; exact .extend F' e j hc he hj h1 h2 h3 h4 (ih h)
  | iso hi _ ih => intro q' h; exact .iso hi (ih h)

/-! ### Representable functions -/

section Rep

variable {S : Type} [CommSemiring S] {R : Type} [CommRing R] (ι : S →+* R)

/-- `f` is a `ℤ`-combination of (images under `ι` of) labelled counts of
`(k, q)`-constructible `L`-labelled patterns, the label `l` being mapped to
the value of the variable `σ l`. -/
def Rep (k q : ℕ) (L : Type) (σ : L → ℕ) (f : ∀ G : SGraph S, (ℕ → G.V) → R) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (F : I → LabelledPattern L) (α : I → ℤ),
    (∀ i, Constructible k q (F i)) ∧
      ∀ (G : SGraph S) (a : ℕ → G.V), ∑ i, α i • ι (homLabelled (F i) G (a ∘ σ)) = f G a

variable {ι}

theorem Rep.congr {k q : ℕ} {L : Type} {σ : L → ℕ} {f g : ∀ G : SGraph S, (ℕ → G.V) → R}
    (h : Rep ι k q L σ f) (hfg : ∀ G a, f G a = g G a) : Rep ι k q L σ g := by
  obtain ⟨I, _, F, α, hc, he⟩ := h
  exact ⟨I, _, F, α, hc, fun G a => (he G a).trans (hfg G a)⟩

theorem Rep.mono {k q q' : ℕ} {L : Type} {σ : L → ℕ} {f : ∀ G : SGraph S, (ℕ → G.V) → R}
    (h : Rep ι k q L σ f) (hq : q ≤ q') : Rep ι k q' L σ f := by
  obtain ⟨I, _, F, α, hc, he⟩ := h
  exact ⟨I, _, F, α, fun i => constructible_mono (hc i) hq, he⟩

theorem Rep.single {k q : ℕ} {L : Type} {σ : L → ℕ} (F : LabelledPattern L) (c : ℤ)
    (hF : Constructible k q F) :
    Rep ι k q L σ (fun G a => c • ι (homLabelled F G (a ∘ σ))) :=
  ⟨Unit, inferInstance, fun _ => F, fun _ => c, fun _ => hF, fun G a => by simp⟩

theorem Rep.add {k q : ℕ} {L : Type} {σ : L → ℕ} {f g : ∀ G : SGraph S, (ℕ → G.V) → R}
    (hf : Rep ι k q L σ f) (hg : Rep ι k q L σ g) :
    Rep ι k q L σ (fun G a => f G a + g G a) := by
  obtain ⟨I, _, F, α, hc, he⟩ := hf
  obtain ⟨J, _, F', α', hc', he'⟩ := hg
  refine ⟨I ⊕ J, inferInstance, Sum.elim F F', Sum.elim α α', ?_, fun G a => ?_⟩
  · rintro (i | j)
    · exact hc i
    · exact hc' j
  · show _ = f G a + g G a
    rw [Fintype.sum_sum_type, ← he, ← he']
    rfl

theorem Rep.mul {k q : ℕ} {L : Type} {σ : L → ℕ} {f g : ∀ G : SGraph S, (ℕ → G.V) → R}
    (hf : Rep ι k q L σ f) (hg : Rep ι k q L σ g) :
    Rep ι k q L σ (fun G a => f G a * g G a) := by
  obtain ⟨I, _, F, α, hc, he⟩ := hf
  obtain ⟨J, _, F', α', hc', he'⟩ := hg
  refine ⟨I × J, inferInstance, fun p => (F p.1).glue (F' p.2), fun p => α p.1 * α' p.2,
    fun p => .glue (hc p.1) (hc' p.2), fun G a => ?_⟩
  show _ = f G a * g G a
  rw [← he, ← he', Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_congr _ _ fun p => ?_
  rw [← Lax382186.GluingProducts.homLabelled_glue, map_mul]
  simp only [zsmul_eq_mul, Int.cast_mul]
  ring

theorem Rep.extend {k q : ℕ} {L L' : Type} [Fintype L'] {σ : L → ℕ} {σ' : L' → ℕ}
    {f : ∀ G : SGraph S, (ℕ → G.V) → R} (h : Rep ι k q L σ f) (e : L → L')
    (he : Function.Injective e) (hcard : Fintype.card L' ≤ k) (hσ : ∀ l, σ' (e l) = σ l) :
    Rep ι k q L' σ' f := by
  obtain ⟨I, _, F, α, hc, heq⟩ := h
  refine ⟨I, inferInstance, fun i => ext (F i) e, α,
    fun i => constructible_ext he hcard (hc i), fun G a => ?_⟩
  rw [← heq]
  refine Fintype.sum_congr _ _ fun i => ?_
  dsimp only
  rw [homLabelled_ext _ he]
  congr 3
  funext l
  simp [hσ]

theorem Rep.forget {k q : ℕ} {L : Type} (x : ℕ) {τ : L → ℕ}
    {f : ∀ G : SGraph S, (ℕ → G.V) → R}
    (h : Rep ι k q (Option L) (fun o => o.elim x τ) f) (hτ : ∀ l, τ l ≠ x) :
    Rep ι k (q + 1) L τ (fun G a => ∑ᶠ v : G.V, f G (Function.update a x v)) := by
  obtain ⟨I, _, F, α, hc, heq⟩ := h
  refine ⟨I, inferInstance, fun i => (F i).forget, α, fun i => .forget (hc i),
    fun G a => ?_⟩
  let : Fintype G.V := Fintype.ofFinite _
  show _ = ∑ᶠ v : G.V, f G (Function.update a x v)
  simp only [← heq, homLabelled_forget, finsum_eq_sum_of_fintype, map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun v => Fintype.sum_congr _ _ fun i => ?_
  congr 3
  funext o
  cases o with
  | none => simp
  | some l => simp [Function.update_of_ne (hτ l)]

end Rep

/-! ### The induction over existential formulas -/

section Main

variable {S : Type} [CommSemiring S] {R : Type} [CommRing R] (ι : S →+* R)

theorem card_two_le {i j : ℕ} {C : Finset ℕ} (h : ({i, j} : Finset ℕ) ⊆ C) :
    Fintype.card (Two i j) ≤ Fintype.card {x // x ∈ C} := by
  simp only [Fintype.card_coe]
  exact Finset.card_le_card h

/-- Move a representation over the labels `{i, j}` to a context `C`. -/
theorem Rep.toContext {k q i j : ℕ} {C : Finset ℕ} (hC : C.card ≤ k)
    (hij : ({i, j} : Finset ℕ) ⊆ C) {f : ∀ G : SGraph S, (ℕ → G.V) → R}
    (h : Rep ι k q (Two i j) Subtype.val f) :
    Rep ι k q {x // x ∈ C} Subtype.val f :=
  h.extend (fun x => ⟨x.1, hij x.2⟩) (fun x y hxy => Subtype.ext (by simpa using hxy))
    (by simpa using hC) (fun _ => rfl)

theorem two_leaf {k i j : ℕ} {C : Finset ℕ} (hC : C.card ≤ k)
    (hij : ({i, j} : Finset ℕ) ⊆ C) {F : LabelledPattern (Two i j)}
    (hs : Function.Surjective F.label) : Constructible k 0 F :=
  .leaf F ((card_two_le hij).trans (by simpa using hC)) hs

open Classical in
theorem rep_eq {k i j : ℕ} {C : Finset ℕ} (hC : C.card ≤ k)
    (hij : ({i, j} : Finset ℕ) ⊆ C) :
    Rep ι k 0 (Two i j) Subtype.val
      (fun _ a => ι (if a i = a j then 1 else 0)) := by
  refine (Rep.single (σ := Subtype.val) (point i j) 1
    (two_leaf hC hij (fun _ => ⟨⟨i, by simp⟩, rfl⟩))).congr fun _ a => ?_
  rw [one_smul]
  exact congrArg ι (homLabelled_point i j _ a)

theorem rep_disc {k i j : ℕ} {C : Finset ℕ} (hC : C.card ≤ k)
    (hij : ({i, j} : Finset ℕ) ⊆ C) (E : Multiset (Sym2 (Two i j))) :
    Rep ι k 0 (Two i j) Subtype.val
      (fun G a => ι (mapValue (disc i j E).toPattern G (fun x => a x.1))) := by
  refine (Rep.single (σ := Subtype.val) (disc i j E) 1
    (two_leaf hC hij (fun x => ⟨x, rfl⟩))).congr fun G a => ?_
  rw [one_smul]
  exact congrArg ι (homLabelled_disc i j E G _)

theorem main_induction (k : ℕ) (W : Finset ℕ) (hW : W.card ≤ k) :
    ∀ ψ : Formula, ψ.IsExistential → ψ.vars ⊆ W → ∀ C : Finset ℕ, ψ.freeVars ⊆ C → C ⊆ W →
      Rep ι k ψ.qr {x // x ∈ C} Subtype.val (fun G a => ι (ψ.eval G a)) := by
  intro ψ
  induction ψ with
  | rel i j =>
    intro _ _ C hC hCW
    have hCk : C.card ≤ k := (Finset.card_le_card hCW).trans hW
    refine ((rep_disc ι hCk hC {s(⟨i, by simp⟩, ⟨j, by simp⟩)}).toContext ι hCk hC).congr
      fun G a => ?_
    simp [mapValue, disc, Formula.eval, SGraph.weight]
  | eq i j =>
    intro _ _ C hC hCW
    have hCk : C.card ≤ k := (Finset.card_le_card hCW).trans hW
    exact ((rep_eq ι hCk hC).toContext ι hCk hC).congr fun G a => by simp [Formula.eval]
  | ne i j =>
    intro _ _ C hC hCW
    have hCk : C.card ≤ k := (Finset.card_le_card hCW).trans hW
    have h := ((rep_disc ι hCk hC 0).add (Rep.single (σ := Subtype.val) (point i j) (-1)
      (two_leaf hCk hC (fun _ => ⟨⟨i, by simp⟩, rfl⟩)))).toContext ι hCk hC
    refine h.congr fun G a => ?_
    have hp := homLabelled_point (S := S) i j G a
    simp only [Function.comp_def] at hp ⊢
    rw [hp]
    simp only [Formula.eval, mapValue, disc, Multiset.map_zero, Multiset.prod_zero, map_one]
    split_ifs <;> simp
  | and φ ψ ih₁ ih₂ =>
    intro hE hV C hC hCW
    simp only [Formula.IsExistential, Formula.vars, Formula.freeVars, Formula.qr,
      Finset.union_subset_iff] at hE hV hC ⊢
    exact ((ih₁ hE.1 hV.1 C hC.1 hCW).mono (le_max_left _ _)).mul
      ((ih₂ hE.2 hV.2 C hC.2 hCW).mono (le_max_right _ _)) |>.congr fun G a => by
        simp [Formula.eval]
  | or φ ψ ih₁ ih₂ =>
    intro hE hV C hC hCW
    simp only [Formula.IsExistential, Formula.vars, Formula.freeVars, Formula.qr,
      Finset.union_subset_iff] at hE hV hC ⊢
    exact ((ih₁ hE.1 hV.1 C hC.1 hCW).mono (le_max_left _ _)).add
      ((ih₂ hE.2 hV.2 C hC.2 hCW).mono (le_max_right _ _)) |>.congr fun G a => by
        simp [Formula.eval]
  | ex x ψ ih =>
    intro hE hV C hC hCW
    simp only [Formula.IsExistential, Formula.vars, Formula.freeVars, Formula.qr,
      Finset.insert_subset_iff] at hE hV hC ⊢
    set D := insert x C with hD
    have hDW : D ⊆ W := Finset.insert_subset hV.1 hCW
    have hDk : D.card ≤ k := (Finset.card_le_card hDW).trans hW
    have hxD : x ∈ D := Finset.mem_insert_self _ _
    have hψD : ψ.freeVars ⊆ D := by
      intro y hy
      by_cases hyx : y = x
      · rw [hyx]; exact hxD
      · exact Finset.mem_insert_of_mem (hC (Finset.mem_erase.2 ⟨hyx, hy⟩))
    have h1 := ih hE hV.2 D hψD hDW
    -- rename the label `x` to `none`
    classical
    let e : {y // y ∈ D} → Option {y // y ∈ D.erase x} := fun y =>
      if h : y.1 = x then none else some ⟨y.1, Finset.mem_erase.2 ⟨h, y.2⟩⟩
    have he : Function.Injective e := by
      intro y z hyz
      simp only [e] at hyz
      split_ifs at hyz with h₁ h₂ h₂
      · exact Subtype.ext (h₁.trans h₂.symm)
      · exact Subtype.ext (by simpa using hyz)
    have hcard : Fintype.card (Option {y // y ∈ D.erase x}) ≤ k := by
      rw [Fintype.card_option, Fintype.card_coe, Finset.card_erase_add_one hxD]
      exact hDk
    have h2 := h1.extend (σ' := fun o => o.elim x Subtype.val) e he hcard (by
      intro y
      simp only [e]
      split_ifs with h
      · exact h.symm
      · rfl)
    have h3 := h2.forget x (fun l => Finset.ne_of_mem_erase l.2)
    have hsub : D.erase x ⊆ C := by
      intro y hy
      obtain ⟨hyx, hy⟩ := Finset.mem_erase.1 hy
      exact (Finset.mem_insert.1 hy).resolve_left hyx
    have h4 := h3.extend (L' := {y // y ∈ C}) (σ' := Subtype.val) (fun y => ⟨y.1, hsub y.2⟩)
      (fun y z hyz => Subtype.ext (by simpa using hyz))
      (by simpa using (Finset.card_le_card hCW).trans hW) (fun _ => rfl)
    refine h4.congr fun G a => ?_
    simp only [Formula.eval]
    rw [map_finsum ι (Set.toFinite _)]
  | all x ψ _ =>
    intro hE
    exact hE.elim

end Main

theorem unlabelled_toPattern (F : LabelledPattern Empty) : F.toPattern.unlabelled = F := by
  cases F with
  | mk P label =>
    simp only [Pattern.unlabelled, LabelledPattern.mk.injEq, heq_eq_eq, true_and]
    funext x
    exact x.elim

theorem homLabelled_empty {S : Type} [CommSemiring S] (F : LabelledPattern Empty)
    (G : SGraph S) (b : Empty → G.V) : homLabelled F G b = hom F.toPattern G := by
  rw [homLabelled_eq_finsum, hom,
    ← finsum_comp_equiv (Equiv.subtypeUnivEquiv (p := fun f : F.V → G.V =>
      ∀ l, f (F.label l) = b l) (fun _ l => l.elim)).symm]
  rfl

/--
---
conclusion: Lax382186.ExistentialToHomCounts.exists_linear_combination
---
By the paper's induction over subformulas (Lemma 4.4 with the extra
disequality base case `x ≠ y ↦ J_≠ - J`), every existential subformula is,
for every context of at most `k` variables containing its free variables, a
`ℤ`-combination of labelled counts of constructible patterns: conjunction is
the gluing product (Lemma 2.6), `∃ x` renames, forgets and extends labels.
For a sentence, the empty context gives unlabelled patterns in `T^k_q`.
-/
theorem exists_linear_combination {S : Type} [CommSemiring S] [Nontrivial S]
    (hS : Cancellative S) {R : Type} [CommRing R] (ι : S →+* R)
    (hι : Function.Injective ι) (k q : ℕ) (φ : Formula)
    (hφ : φ.IsExistential) (hs : φ.IsSentence) (hk : φ.vars.card ≤ k) (hq : φ.qr ≤ q) :
    ∃ (m : ℕ) (F : Fin m → Pattern) (α : Fin m → ℤ), (∀ i, InT k q (F i)) ∧
      ∀ G : SGraph S, ∑ i, α i • ι (hom (F i) G) = ι (φ.value G) := by
  have h0 := main_induction ι k φ.vars hk φ hφ subset_rfl ∅ (by rw [hs]) (Finset.empty_subset _)
  have h1 := (h0.mono hq).extend (L' := Empty) (σ' := Empty.elim)
    (fun x => absurd x.2 (Finset.notMem_empty _))
    (fun x => absurd x.2 (Finset.notMem_empty _)) (by simp) (fun x => absurd x.2
      (Finset.notMem_empty _))
  obtain ⟨I, _, F, α, hc, heq⟩ := h1
  let eqv := Fintype.equivFin I
  refine ⟨Fintype.card I, fun j => (F (eqv.symm j)).toPattern, fun j => α (eqv.symm j),
    fun j => ?_, fun G => ?_⟩
  · unfold InT
    rw [unlabelled_toPattern]
    exact hc _
  · have h2 := heq G (fun _ => Classical.arbitrary G.V)
    simp only at h2
    rw [Formula.value, ← h2]
    rw [← Equiv.sum_comp eqv.symm]
    refine Fintype.sum_congr _ _ fun j => ?_
    rw [homLabelled_empty]

end Lax382186Proofs.ExistentialToHomCounts
