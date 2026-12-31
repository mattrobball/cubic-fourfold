module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.cells

/-!
# The label of a vertical arrow is unique
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w}}
  {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}

/-- The label over a given object of a vertical arrow is unique. -/
theorem HasVerticalLabel.unique {V : C} {b : Over S} {g g' : P.obj (op b)}
    {φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y}
    (h : HasVerticalLabel V g φ) (h' : HasVerticalLabel V g' φ) : g = g' := by
  obtain ⟨-, β, hβ, e⟩ := (hasVerticalLabel_iff V g φ).mp h
  obtain ⟨-, β', hβ', e'⟩ := (hasVerticalLabel_iff V g' φ).mp h'
  obtain rfl := over_vertical_unique β' β hβ' hβ
  obtain ⟨γ, -, -, hγ⟩ := over_vertical_exists_inv β' hβ
  have key : ∀ k : P.obj (op b), P.map γ.op (P.map β'.op k) = k := fun k =>
    (congrArg (fun f => f k) (congrArg GrpCat.Hom.hom (P.map_comp β'.op γ.op))).symm.trans
      ((congrArg (fun f : b ⟶ b => P.map f.op k) hγ).trans
        (congrArg (fun f => f k) (congrArg GrpCat.Hom.hom (P.map_id (op b)))))
  exact (key g).symm.trans ((congrArg _ (e.symm.trans e')).trans (key g'))

/-- Every arrow over the identity of `V` has its label, over the source. -/
theorem hasVerticalLabel_self {V : C}
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y)
    (hx : x.base.left = V) (h : (Over.forget S).IsHomLift (𝟙 V) (labelledArrowBase φ)) :
    HasVerticalLabel V (labelledArrowLabel φ) φ :=
  (hasVerticalLabel_iff V _ φ).mpr ⟨h, 𝟙 _, over_vertical_id hx,
    (congrArg (fun f => f (labelledArrowLabel φ))
      (congrArg GrpCat.Hom.hom (P.map_id (op x.base)))).symm⟩

end HodgeAtoms.Stack
