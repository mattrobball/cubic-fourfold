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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.disconnected_fiber_gw_invariants.stable_map_component_factorization.markedMapTargetHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.family_invariance.disconnected_fiber_gw_invariants.stable_map_component_factorization.markedMapTargetHom_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.closed_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_strong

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

theorem markedFamilyMapOfTotal {S Y Y' : Scheme.{0}} {p : Y ⟶ S} {q : Y' ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor q n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor p n).ObjectProperty) [Q.IsClosedUnderMapObj]
    (hP : ∀ U : (Over S)ᵒᵖ, IsGroupoid (P.fullsubcategory.obj ⟨U⟩))
    (hQ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Q.fullsubcategory.obj ⟨U⟩))
    (sP : P.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (sQ : Q.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    (u : Y' ⟶ Y)
    (h : ∃ F : P.fullsubcategory.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck,
      F.Full ∧ F.Faithful ∧
      ∃ hb : ∀ x, (F.obj x).base = x.base,
      (∀ {x y} (f : x ⟶ y), (F.map f).base ≫ eqToHom (hb y) =
        eqToHom (hb x) ≫ f.base) ∧
      ∃ e : ∀ x, (F.obj x).fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (F.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P f) ∧
      ∀ x, (e x).hom ≫ x.fiber.obj.of.obj.curve.toBase =
          (F.obj x).fiber.obj.of.obj.curve.toBase ≫ (eqToHom (hb x)).left ∧
        (∀ a, (F.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (eqToHom (hb x)).left ≫ x.fiber.obj.of.obj.curve.marking a) ∧
        (F.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (F.obj x).base.hom =
          (e x).hom ≫ x.fiber.obj.of.obj.map ≫ pullback.fst q x.base.hom ≫ u) :
    ∃ k : StackOver.Hom (StackOver.ofSlice _ hP sP) (StackOver.ofSlice _ hQ sQ),
      (∀ T, (k.left.app T).toFunctor.Full ∧ (k.left.app T).toFunctor.Faithful) ∧
      MarkedFamilyComparison Q P k.left (𝟙 _) u := by
  obtain ⟨F,hf,hg,hb,hn,e,he,hk⟩ := h
  obtain ⟨α,hα,hbase,hc⟩ := markedFamilyStrongOfTotal P Q u
    (fun U => sliceExtension_isGroupoid hQ U.unop) F hb hn e he hk
  let k : StackOver.Hom (StackOver.ofSlice _ hP sP) (StackOver.ofSlice _ hQ sQ) :=
    Over.homMk (show StackInGroupoids.Hom (StackOver.ofSlice _ hP sP).X
      (StackOver.ofSlice _ hQ sQ).X from α) hbase
  exact ⟨k, fun T => hα T.as.unop, hc⟩

/-- Closed target inclusions act fully faithfully on the corresponding fixed-degree stacks. -/
@[blueprint "HodgeAtoms.Stack.stableMapClosedTargetMap"]
theorem stableMapClosedTargetMap (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint V'.over))
    (hβ' : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β) :
    ∃ k : StackOver.Hom (stableMapDMRealization V' n β') (stableMapDMRealization V n β),
      (∀ T, (k.left.app T).toFunctor.Full ∧ (k.left.app T).toFunctor.Faithful) ∧
      MarkedFamilyComparison (degreeStableMapProperty V n β) (degreeStableMapProperty V' n β')
        k.left (𝟙 _) j.left := by
  exact markedFamilyMapOfTotal (degreeStableMapProperty V' n β') (degreeStableMapProperty V n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} V' n β')
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} V n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} V' n β')
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} V n β)
    j.left (stableMapClosedTargetTotal V V' j n β β' hβ')

end HodgeAtoms.Stack
