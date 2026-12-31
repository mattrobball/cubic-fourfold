module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- The underlying action map of the represented cone action is the cone scaling
as a strong transformation of represented stacks. -/
theorem Cone.representedStackAction_action {S U : Scheme.{u}} (sU : U ⟶ S)
    {B : GradedConeAlgebra U} (cone : Cone U B) :
    (cone.representedStackAction sU).action = cone.representedStackScaling sU := by
  rfl

end HodgeAtoms.Cones
