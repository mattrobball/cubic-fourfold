module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
import all HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fibre_arrows.api

/-!
# The base and the label of the arrow with a given label
-/

public section

open CategoryTheory Opposite CategoryTheory.Pseudofunctor HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe v w v₁ u₁ r

set_option backward.isDefEq.respectTransparency false

variable {C : Type u₁} [Category.{v₁} C] {P : Cᵒᵖ ⥤ GrpCat.{r}}
  (B : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) ⥤ᵖ Cat.{v, w})
  {U : C} (g : P.obj (op U)) (x : B.obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)

/-- The arrow with a given label lies over the identity. -/
theorem labelledArrowBase_labelArrow : labelledArrowBase (labelArrow B g x) = 𝟙 U := by
  unfold labelledArrowBase labelArrow
  rfl

/-- The arrow with label `g` has label `g`. -/
theorem labelledArrowLabel_labelArrow : labelledArrowLabel (labelArrow B g x) = g := by
  unfold labelledArrowLabel labelArrow
  exact P.singleObjFiber_def _

end HodgeAtoms
