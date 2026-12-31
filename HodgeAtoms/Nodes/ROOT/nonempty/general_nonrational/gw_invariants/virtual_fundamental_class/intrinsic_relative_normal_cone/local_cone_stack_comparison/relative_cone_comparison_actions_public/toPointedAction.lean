module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConePointedActionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_comparison_actions_public.RelativeConeQuotientScalarActionData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal






/-- Forget the quotient-presentation data of a scalar action, keeping its slice stack
and pointed contracting affine-line action. -/
def RelativeConeQuotientScalarActionData.toPointedAction {T : Scheme.{u}}
    {F : LocallyDiscrete (Over T)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    (D : RelativeConeQuotientScalarActionData F) :
    RelativeConePointedActionData F where
  locallySmall := D.locallySmall
  groupoid := D.groupoid
  stack := D.stack
  action := D.action












end HodgeAtoms.Stack
