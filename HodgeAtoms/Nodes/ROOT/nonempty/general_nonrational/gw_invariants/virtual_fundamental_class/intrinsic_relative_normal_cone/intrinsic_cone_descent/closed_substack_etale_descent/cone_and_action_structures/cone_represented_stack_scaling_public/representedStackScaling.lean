module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_public.stackScaling

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CartesianMonoidalCategory MonoidalCategory HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false

namespace RepresentedCone

attribute [local instance] CategoryTheory.uliftCategory


variable {S U : Scheme.{u}} (sU : U ⟶ S) (C : Over U)
set_option hygiene false in
local notation "L" => (AffineSpace PUnit.{u + 1} U).asOver U
set_option hygiene false in
local notation "D" => actionDomain (schemeStack U) (schemeStack C.left)
  (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)



end RepresentedCone

/-- Apply the cone scaling to the scalar and the cone point in the stack action domain. -/
@[blueprint "cone_represented_stack_scaling"]
def Cone.representedStackScaling (sU : U ⟶ S) {B : GradedConeAlgebra U} (cone : Cone U B) :
    let C := ((gradedRelativeSpec U).obj (op B.B)).fst
    actionDomain (schemeStack U) (schemeStack C.left) (HodgeAtoms.schemeStackMap C.hom)
      (HodgeAtoms.schemeStackMap sU) ⟶ (schemeStack C.left).toSchPseudofunctor :=
  RepresentedCone.stackScaling sU ((MorphismProperty.Over.forget _ _ U).obj
    ((gradedRelativeSpec U).obj (op B.B)).fst) cone.scaling.smul

end HodgeAtoms.Cones
