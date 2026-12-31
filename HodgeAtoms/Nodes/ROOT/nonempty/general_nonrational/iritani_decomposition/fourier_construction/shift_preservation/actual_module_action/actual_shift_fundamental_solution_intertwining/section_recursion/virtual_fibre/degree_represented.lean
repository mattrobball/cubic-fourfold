module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.target_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_inclusion
public import HodgeAtoms.Nodes.«def».chow.refined_gysin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
import HodgeAtoms.Nodes.def.stack_layer.fiberwise_equiv_of_total_equiv

import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_atlas_coverage
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_recover_degree
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_complex_point_in_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_chart_coproduct_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.curve_cycle_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_stable_extension
import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.represented_inclusion

public section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped Classical

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
  smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- A family of stable maps on a nonempty test scheme represents its homology degree in the unique numerical class over the specified pushforward. -/
@[blueprint "HodgeAtoms.Stack.stableMapDegreeRepresentedOfFamily"]
theorem stableMapDegreeRepresentedOfFamily (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ)
    (δ : effectiveNumericalCurveClasses V'.structureMap)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
        numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hrep : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' ∈
      representedStableMapHomologyClasses V.over (numericalInclusionPushforward j.left (Over.w j) δ))
    (T : Scheme.{0}) (t : T) (x : St[(stableMapDMRealization V' n β').X].obj ⟨op T⟩) :
    β' ∈ representedStableMapHomologyClasses V'.over δ := by
  let X := stableMapDMRealization V' n β'
  have hX := stableMapDMRealization_properties.{0} V' n β'
  obtain ⟨_,A,_,hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff X).mp hX.2.2.1
  let E := StackInGroupoids.yonedaEquiv T X.X
  let y := (StackInGroupoids.yonedaEquiv A.U X.X).functor.obj A.map
  obtain ⟨W,p,q,hp,hw,_,_,he⟩ := A.etaleLocalAtlasLiftEta X.X (E.inverse.obj x)
  obtain ⟨w,_⟩ := hw t
  let U := Over.mk (X.str y)
  letI : LocallyOfFiniteType U.hom := hA
  obtain ⟨s,_⟩ := finiteTypeComplexPointInComponent U (q t w)
  obtain ⟨z,_⟩ := ((hX.1 A.U (X.str y)).2 y).mp rfl
  let ξ : MarkedMapObject V'.structureMap U.hom n := z.obj
  have hx : (degreeStableMapProperty V' n β').prop ⟨op U⟩ ξ := z.property
  let D := Over.mk (𝟙 SC)
  let : LocallyOfFiniteType D.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 SC))
  let : QuasiCompact D.hom := inferInstanceAs (QuasiCompact (𝟙 SC))
  let η := ((markedMapSlicePseudofunctor V'.structureMap n).map s.op.toLoc).toFunctor.obj ξ
  have hη : (degreeStableMapProperty V' n β').prop ⟨op D⟩ η :=
    (degreeStableMapProperty_isClosed V' n β').map_obj hx s.op.toLoc
  let F : GenusZeroStableMap V'.over n β' D :=
    ⟨⟨η,degreeStableMapProperty_stable hη⟩,(seidelPointDegree V'.over η β').mpr
      (by rw [show η = _ from markedMapSlicePseudofunctor_map_obj V'.structureMap n s ξ]
          exact degreeStableMapProperty_fibreDegree V' s ξ hx)⟩
  let c : effectiveNumericalCurveClasses V'.structureMap :=
    ⟨_,markedMapPointImageCycle_mem_effective V'.structureMap n η⟩
  have hc : β' ∈ representedStableMapHomologyClasses V'.over c := ⟨n,F,rfl⟩
  obtain ⟨m,G,hG⟩ := representedStableMapHomologyClasses_inclusion V V' j c β' hc
  have hcd : c = δ := huniq c (Subtype.ext
    (hG.symm.trans (quotient_mk_markedMapPointImageCycle_eq V _ G hrep)))
  exact hcd ▸ hc

end HodgeAtoms.Stack
