module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
variable {B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ
  Cat.{v, w}}
  {x y : (P.singleObjSection.toFunctor.toPseudofunctor.comp B).CoGrothendieck}

/-- The base of an arrow of the labelled total category, unfolded. -/
theorem labelledArrowBase_eq
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    HEq (labelledArrowBase φ) φ.base.unop.base.unop := by
  with_unfolding_all exact HEq.rfl

/-- The label of an arrow of the labelled total category, unfolded. -/
theorem labelledArrowLabel_eq
    (φ : (labelledTotalInclusion B P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion B P.singleObjSection.toFunctor).obj y) :
    HEq (labelledArrowLabel φ) (P.singleObjFiber φ.base.unop) := by
  with_unfolding_all exact HEq.rfl

end HodgeAtoms.Stack
