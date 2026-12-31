module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.vertical_label
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# The label of the arrow with a given label
-/

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}
  {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
    Cat.{w, w'}}

/-- The arrow with label `g` over an object over `V`, preceded by an equality of objects, has
label `g`. -/
theorem hasVerticalLabel_eqToHom_labelArrow {V : C} {U : Over S} (hU : U.left = V)
    (g : P.obj (op U)) (x : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
    {y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}
    (h : y = ⟨U, (B.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj x⟩) :
    HasVerticalLabel (y := ⟨U, x⟩) V g
      ((labelledTotalInclusion B P.singleObjSection.toFunctor).map (eqToHom h) ≫
        labelArrow B g x) := by
  subst h
  have hid : (Over.forget S).IsHomLift (𝟙 V) (𝟙 U) := IsHomLift.id (p := Over.forget S) hU
  refine HasVerticalLabel.map_comp ?_ _ hid
  refine (hasVerticalLabel_iff V g _).mpr ⟨hid, 𝟙 U, hid, ?_⟩
  refine (P.singleObjFiber_def _).trans ?_
  exact (congrArg (fun k => k g) (congrArg GrpCat.Hom.hom (P.map_id (op U)))).symm

end HodgeAtoms.Stack
