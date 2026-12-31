module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

public section
open CategoryTheory Opposite Bicategory CategoryTheory.Pseudofunctor
open HodgeAtoms.Stack
namespace HodgeAtoms

theorem bigJFixed_unit_translation {C : Type 1} [Category.{0} C] {P : Cᵒᵖ ⥤ GrpCat.{0}}
    {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{0,1}}
    (x : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck) :
    (labelledTotalInclusion B P.singleObjSection.toFunctor).map
      ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp B) x.base).map
      (((P.singleObjSection.toFunctor.toPseudofunctor.comp B).mapId ⟨op x.base⟩).hom.toNatTrans.app x.fiber)) =
      labelArrow B (1 : P.obj (op x.base)) x.fiber := by
  refine CoGrothendieck.Hom.ext _ _ rfl ?_
  refine Eq.trans ?_ ((Iso.hom_inv_id_app (Cat.Hom.toNatIso
    ((P.singleObjSection.toFunctor.toPseudofunctor.comp B).mapId ⟨op x.base⟩)) x.fiber).trans ?_)
  · rfl
  · exact (Category.comp_id _).symm
end HodgeAtoms
