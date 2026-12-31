module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section_naturality
public section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc v u w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})

variable {X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {O : Sheaf J CommRingCat.{w}}

/-- The component of the zero-section restriction isomorphism is its pointwise comparison. -/
@[blueprint "scalar_zero_restriction_hom_app"]
theorem scalarZeroRestriction_hom_app
    (L : StructureSheafLinearPicardStack J O P) {T T' : C} (f : T' ⟶ T)
    (x : X.obj ⟨op T⟩) :
    (scalarZeroRestriction L f).hom.app x = (scalarZeroRestrictionApp L f x).hom := by
  rfl

end HodgeAtoms.Stack
