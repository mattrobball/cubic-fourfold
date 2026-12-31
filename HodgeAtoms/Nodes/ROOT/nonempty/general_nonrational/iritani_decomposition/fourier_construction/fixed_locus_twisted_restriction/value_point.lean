module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map_helpers
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.maps_restrict_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.test_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "at(" f "," z ")" => (CoGrothendieck.map f).obj z
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom
/-- **The evaluation at a point.** The `i`-th evaluation map sends a stable map over `S` to its
`i`-th marked section followed by its map to the target. -/
theorem bigJFixed_value_point {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    (i : Fin n) (S : Scheme.{0}) (w : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    (fib[(show StackInGroupoids.Hom M(Y,n,β).X (schemeStack Y.scheme) from
        (evaluationProductMorphism Y n β).left.vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i))),⟨op S⟩].obj w).down.as =
      (stableMapCurveMark i (CoGrothendieck.mk S w)).1 ≫ target(Y,n,β,CoGrothendieck.mk S w) := by
  let := degreeStableMapProperty_isClosed Y n β
  obtain ⟨g, η, hη⟩ := exists_inclFibre_obj_eq
    (F := (degreeStableMapProperty Y n β).fullsubcategory) w
  change (fib[schemeStackMap (WidePullback.π (fun _ : Fin n => Y.over.hom) i), ⟨op S⟩].obj
      (fib[(evaluationProductMorphism Y n β).left, ⟨op S⟩].obj
        w)).down.as = _
  erw [schemeStackMap_point_down_as, ← hη]
  change pt (yoneda.obj (schemePower Y.over n).left)
      (((evaluationProductMorphism Y n β).left.app ⟨op S⟩).toFunctor.obj
        ((inclFibre S g).obj η)) ≫
      WidePullback.π (fun _ : Fin n => Y.over.hom) i = _
  rw [evaluationProductMorphism_onFamily Y n β S g η,
    show (schemePowerLift Y.over n
        (fun j => degreeEvaluationOver Y n β (Over.mk g) j η)).left ≫
        WidePullback.π (fun _ : Fin n => Y.over.hom) i =
      (degreeEvaluationOver Y n β (Over.mk g) i η).left from
      congrArg Over.Hom.left (schemePowerLift_proj Y.over n _ i),
    degreeEvaluationOver_eq_markedMapMark Y n β (Over.mk g) i η]
  erw [markedMapMark_left]
  rfl

end HodgeAtoms.Stack
