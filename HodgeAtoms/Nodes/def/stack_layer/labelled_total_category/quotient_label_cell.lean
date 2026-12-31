module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.fixing_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The cell of a quotient map given by the labels of an action
-/

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w w' v₁ u₁ r

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false

variable {C : Type u₁} [Category.{v₁} C] {S : C} {P : (Over S)ᵒᵖ ⥤ GrpCat.{r}}

local notation "Lab(" P ")" => Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)
local notation "Drop(" P ", " K ")" => (Grothendieck.forget
  (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K
local notation "Ext(" P ", " B ")" =>
  sliceExtension ((P).singleObjSection.toFunctor.toPseudofunctor.comp B)
local notation "Inc(" P ", " B ")" => labelledTotalInclusion B (P).singleObjSection.toFunctor
local notation "Fgt(" P ", " K ")" =>
  labelledTotalForget (Grothendieck.forget (P ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K
local notation "Cmp(" P ", " α "; " i ")" =>
  Pseudofunctor.CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ Pseudofunctor.CoGrothendieck.map
      ((P).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
variable {B : LocallyDiscrete Lab(P) ⥤ᵖ Cat.{w, w'}} {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
  (q : B ⟶ Drop(P, K)) {t : Ext(P, B) ⟶ Ext(P, Drop(P, K))} (e : Cmp(P, q; t))
  {W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{max v₁ w, max u₁ v₁ w'}} {act pr : W ⟶ Ext(P, B)}
  (tr : totalAfter Inc(P, B) act ≅ totalAfter Inc(P, B) pr)

/-- Let `t` be a quotient map given by a transformation `q` to a stack without labels. A cell from the
projection to the action, followed by `t`, is the one given by the labels if it is inverse to the image
of the translation after forgetting the labels. -/
@[blueprint "is_quotient_label_cell"]
def IsQuotientLabelCell (m : pr ≫ t ≅ act ≫ t) : Prop :=
  ∀ (V : C) (z : W.obj ⟨op V⟩),
    Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z ≫ conjugateArrow q e (tr.hom.app ⟨V, z⟩)) =
      𝟙 _

/-- The defining identity of the cell given by the labels. -/
theorem isQuotientLabelCell_iff (m : pr ≫ t ≅ act ≫ t) :
    IsQuotientLabelCell q e tr m ↔ ∀ (V : C) (z : W.obj ⟨op V⟩),
      Fgt(P, K).map (cellTotal Inc(P, Drop(P, K)) m V z ≫ conjugateArrow q e (tr.hom.app ⟨V, z⟩)) =
        𝟙 _ := Iff.rfl

end HodgeAtoms.Stack
