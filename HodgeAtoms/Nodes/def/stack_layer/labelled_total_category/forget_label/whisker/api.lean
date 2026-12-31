module

public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.forget_label.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category

/-!
# Forgetting labels commutes with a map which does not use the labels
-/

public section

open CategoryTheory Opposite Bicategory
open CategoryTheory.Pseudofunctor
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe v w v₁ u₁ r

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

/-- A transformation of stacks without labels acts on labelled arrows; if an arrow is an identity
after forgetting its label, so is its image. -/
theorem labelledTotalForget_labelledArrowMap_eq_id {K K' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v, w}}
    (d : K ⟶ K')
    {x : (P.singleObjSection.toFunctor.toPseudofunctor.comp
      ((Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp
        K)).CoGrothendieck}
    (ψ : (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj x ⟶
      (labelledTotalInclusion _ P.singleObjSection.toFunctor).obj x)
    (h : (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat))
      K).map ψ = 𝟙 _) :
    (labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K').map
      (labelledArrowMap ((Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.whiskerLeft d) ψ) = 𝟙 _ := by
  let D := CoGrothendieck.map ((unopUnop Cᵒᵖ).toPseudofunctor.whiskerLeft d)
  have h₁ : (labelledTotalForget (Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K').map
      (labelledArrowMap ((Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.whiskerLeft d) ψ) =
      D.map ((labelledTotalForget (Grothendieck.forget
        (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K).map ψ) := rfl
  exact h₁.trans ((congrArg D.map h).trans (D.map_id _))

end HodgeAtoms.Stack
