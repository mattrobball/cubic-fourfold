module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_vertex_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_scaling_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_scalar_isos
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_scalar_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_comparisons_coherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_scaling_public.representedStackScaling

@[expose] public noncomputable section

open CategoryTheory Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open CartesianMonoidalCategory MonoidalCategory
open scoped CommRingObj MonObj
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

attribute [local instance] CategoryTheory.uliftCategory

open RepresentedCone

set_option maxHeartbeats 500000 in
/-- Cone scaling induces coherent comparison isomorphisms on the represented stack. -/
@[blueprint "cone_represented_stack_comparisons"]
theorem Cone.representedStackComparisons {S U : Scheme.{u}} (sU : U ⟶ S)
    {B : GradedConeAlgebra U} (cone : Cone U B) :
    let C := ((gradedRelativeSpec U).obj (op B.B)).fst
    let q := HodgeAtoms.schemeStackMap C.hom
    let p := HodgeAtoms.schemeStackMap sU
    let e := HodgeAtoms.schemeStackMap cone.vertex.left
    let a := cone.representedStackScaling sU
    ∃ eOver aOver unitIso zeroIso assocIso restrictSection,
      coherentComparisons (schemeStack U) (schemeStack C.left) q p e eOver a aOver
        unitIso zeroIso assocIso restrictSection := by
  have comparisons (C : Over U) (vertex : Over.mk (𝟙 U) ⟶ C)
      (scaling : ModObj ((AffineSpace PUnit.{u + 1} U).asOver U) C)
      (scalingZero :
        lift (0 : C ⟶ (AffineSpace PUnit.{u + 1} U).asOver U) (𝟙 C) ≫ scaling.smul =
          Over.homMk C.hom (Category.comp_id _) ≫ vertex) :
      ∃ eOver aOver unitIso zeroIso assocIso restrictSection,
        coherentComparisons (schemeStack U) (schemeStack C.left)
          (HodgeAtoms.schemeStackMap C.hom) (HodgeAtoms.schemeStackMap sU)
          (HodgeAtoms.schemeStackMap vertex.left) eOver (stackScaling sU C scaling.smul) aOver
          unitIso zeroIso assocIso restrictSection := by
    obtain ⟨eOver⟩ := representedVertexOver C.hom vertex.left (Over.w vertex)
    obtain ⟨aOver⟩ := representedScalingOver sU C scaling.smul
    obtain ⟨⟨unitIso, zeroIso, assocIso⟩⟩ := representedScalarIsos sU C vertex scaling scalingZero
    obtain ⟨restrictSection⟩ := representedScalarRestriction sU C
    exact ⟨eOver, aOver, unitIso, zeroIso, assocIso, restrictSection,
      representedComparisonsCoherent (HodgeAtoms.schemeStackMap C.hom)
        (HodgeAtoms.schemeStackMap sU) (HodgeAtoms.schemeStackMap vertex.left)
        (stackScaling sU C scaling.smul) _ _ _ _ _ _⟩
  exact comparisons _ cone.vertex cone.scaling cone.scaling_zero

end HodgeAtoms.Cones
