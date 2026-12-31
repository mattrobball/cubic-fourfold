module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_comparisons

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option maxHeartbeats 500000 in
/-- Cone scaling gives a pointed contracting action on the represented stack. -/
@[blueprint "cone_represented_stack_action"]
def Cone.representedStackAction {S U : Scheme.{u}} (sU : U ⟶ S)
    {B : GradedConeAlgebra U} (cone : Cone U B) :
    let C := ((gradedRelativeSpec U).obj (op B.B)).fst
    PointedContractingA1Action (schemeStack U) (schemeStack C.left)
      (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU) :=
  let h := cone.representedStackComparisons sU
  let actionLaws := h.choose_spec.choose_spec
  { zeroSection := HodgeAtoms.schemeStackMap cone.vertex.left
    zeroSection_over := h.choose
    action := cone.representedStackScaling sU
    action_over := h.choose_spec.choose
    unitIso := actionLaws.choose
    zeroIso := actionLaws.choose_spec.choose
    assocIso := actionLaws.choose_spec.choose_spec.choose
    restrictSection := actionLaws.choose_spec.choose_spec.choose_spec.choose
    coherence := actionLaws.choose_spec.choose_spec.choose_spec.choose_spec }

end HodgeAtoms.Cones
