import Lax382186.GluingProducts
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Lax382186Proofs.GluingProducts

open Lax382186.SGraphs Lax382186.Patterns Lax382186.HomomorphismCounts

variable {S : Type} [CommSemiring S] {L : Type}

/-- The maps `V(F) → V(G)` sending the vertex labelled `l` to `b l`. -/
abbrev Resp (F : LabelledPattern L) (G : SGraph S) (b : L → G.V) : Type :=
  {f : F.V → G.V // ∀ l, f (F.label l) = b l}

/-- The labelled count as a sum over the label-respecting maps. -/
theorem homLabelled_eq_finsum (F : LabelledPattern L) (G : SGraph S) (b : L → G.V) :
    homLabelled F G b = ∑ᶠ f : Resp F G b, mapValue F.toPattern G f.1 :=
  (finsum_subtype_eq_finsum_cond (f := fun f => mapValue F.toPattern G f) _).symm

/-- The value of a map on the gluing product is the product of the values of
its restrictions to the two factors. -/
theorem mapValue_glue (F₁ F₂ : LabelledPattern L) (G : SGraph S)
    (f : (F₁.glue F₂).V → G.V) :
    mapValue (F₁.glue F₂).toPattern G f =
      mapValue F₁.toPattern G (f ∘ Quot.mk _ ∘ Sum.inl) *
        mapValue F₂.toPattern G (f ∘ Quot.mk _ ∘ Sum.inr) := by
  simp only [mapValue, LabelledPattern.glue, Multiset.map_add, Multiset.prod_add,
    Multiset.map_map]
  congr 2 <;> refine Multiset.map_congr rfl fun e _ => ?_ <;>
    induction e using Sym2.ind <;> rfl

/-- Label-respecting maps on the gluing product correspond to pairs of
label-respecting maps on the factors. -/
def glueEquiv (F₁ F₂ : LabelledPattern L) (G : SGraph S) (b : L → G.V) :
    Resp (F₁.glue F₂) G b ≃ Resp F₁ G b × Resp F₂ G b where
  toFun f :=
    (⟨f.1 ∘ Quot.mk _ ∘ Sum.inl, fun l => f.2 l⟩,
     ⟨f.1 ∘ Quot.mk _ ∘ Sum.inr, fun l => by
        have h : Quot.mk (LabelledPattern.GlueRel F₁ F₂) (Sum.inl (F₁.label l)) =
            Quot.mk _ (Sum.inr (F₂.label l)) := Quot.sound ⟨l, rfl, rfl⟩
        exact (congrArg f.1 h).symm.trans (f.2 l)⟩)
  invFun p :=
    ⟨Quot.lift (Sum.elim p.1.1 p.2.1) (by
        rintro _ _ ⟨l, rfl, rfl⟩
        simp [p.1.2 l, p.2.2 l]), fun l => p.1.2 l⟩
  left_inv f := Subtype.ext (funext fun x => Quot.inductionOn x fun s => by cases s <;> rfl)
  right_inv p := rfl

/--
---
conclusion: Lax382186.GluingProducts.homLabelled_glue
---
Label-respecting maps on the gluing product correspond bijectively (via
`Quot.lift`) to pairs of label-respecting maps on the two factors, and the
value of such a map is the product of the values of its two restrictions;
distributivity gives the product of the two sums.
-/
theorem homLabelled_glue {S : Type} [CommSemiring S] {L : Type}
    (F₁ F₂ : LabelledPattern L) (G : SGraph S) (b : L → G.V) :
    homLabelled F₁ G b * homLabelled F₂ G b = homLabelled (F₁.glue F₂) G b := by
  classical
  rw [homLabelled_eq_finsum, homLabelled_eq_finsum, homLabelled_eq_finsum]
  let := Fintype.ofFinite (Resp F₁ G b)
  let := Fintype.ofFinite (Resp F₂ G b)
  let := Fintype.ofFinite (Resp (F₁.glue F₂) G b)
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv (glueEquiv F₁ F₂ G b).symm _ _ fun p => ?_)
  rw [mapValue_glue]
  rfl

end Lax382186Proofs.GluingProducts
