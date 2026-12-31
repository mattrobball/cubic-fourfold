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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.coverage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.base_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.push_degree
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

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

/-- The fully faithful maps giving vertical forms on the smaller target
are open and partition the base-changed family by represented degree. -/
@[blueprint "HodgeAtoms.Stack.verticalDegreePartition"]
theorem verticalDegreePartition (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ)
    (δ : effectiveNumericalCurveClasses V'.structureMap)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
        numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hrep : β ∈ representedStableMapHomologyClasses V.over (numericalInclusionPushforward j.left (Over.w j) δ))
    (W : StackOver SC)
    {B' : Scheme.{0}} (p' : V'.scheme ⟶ B') (b : B' ⟶ SC)
    (hp' : p' ≫ b = V'.structureMap) (m : Fin n)
    (F : St[W.X] ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory)
    (a : St[W.X] ⟶ sliceExtension (stableMapSlicePseudofunctor p' n))
    (ff : ∀ T, (a.app T).toFunctor.Full ∧ (a.app T).toFunctor.Faithful)
    (c : MarkedFamilyComparison (degreeStableMapProperty V n β) (stableMapObjectProperty p' n)
      F a j.left)
    (h : ∀ γ, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β →
      StackOver.Hom (stableMapDMRealization V' n γ) W)
    (fh : ∀ γ e T, ((h γ e).left.app T).toFunctor.Full ∧ ((h γ e).left.app T).toFunctor.Faithful)
    (hv : ∀ γ e, IsVerticalForm V' p' b hp' n m γ
      ((show St[(stableMapDMRealization V' n γ).X] ⟶ St[W.X] from (h γ e).left) ≫ a)) :
    (∀ γ e, representableOpenImmersion St[W.X] St[(stableMapDMRealization V' n γ).X]
      (h γ e).left) ∧
      ∃ part : ConePresentationPartition W
          {β' // β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)},
        ∀ x (T : Scheme.{0}) (w : W.X.toSchPseudofunctor.obj ⟨op T⟩),
          (∃ y, Nonempty (((h x.1 ((Finset.mem_filter (p := fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)).mp x.2).2).left.app ⟨op T⟩).toFunctor.obj y ≅ w)) ↔
            (part.piece x).objects.prop ⟨op T⟩ w := by
  let v := verticalInclusion p' b V'.structureMap hp' n m
  let L := a ≫ v
  obtain ⟨fv,cv⟩ := verticalInclusion_comparison p' b V'.structureMap hp' n m
  have fl : ∀ T, (L.app T).toFunctor.Full ∧ (L.app T).toFunctor.Faithful := by
    intro T
    have := (ff T).1
    have := (ff T).2
    have : (v.app T).toFunctor.Full := (fv T.as.unop).1
    have : (v.app T).toFunctor.Faithful := (fv T.as.unop).2
    exact ⟨inferInstanceAs ((a.app T).toFunctor ⋙ (v.app T).toFunctor).Full,
      inferInstanceAs ((a.app T).toFunctor ⋙ (v.app T).toFunctor).Faithful⟩
  have cmp := c.comp ((cv.pull m a).swap m) (Category.id_comp j.left)
  have hi : ∀ γ e (T : Scheme.{0}) (x : St[W.X].obj ⟨op T⟩),
      let z := (L.app ⟨op T⟩).toFunctor.obj x
      ((h γ e).left.app ⟨op T⟩).toFunctor.essImage x ↔
        (degreeStableMapProperty V' n γ).prop ⟨op z.val.base⟩ z.val.fiber.obj := by
    intro γ e
    let l : St[(stableMapDMRealization V' n γ).X] ⟶ St[W.X] := (h γ e).left
    exact stableDegreeImageOfComparison V' n γ (W := W.X) (h γ e).left L fl
      (whiskerRightIso (α_ l a v).symm (sliceExtensionMap (stableMapObjectProperty V'.structureMap n).ι)
        ≪≫ (hv γ e).iso.some.symm)
  have ho := fun γ e => stableDegreeOpenOnStack V' n γ
    (A := (stableMapDMRealization V' n γ).X) (W := W.X) (h γ e).left L (fh γ e) (hi γ e)
  exact ⟨ho,stableDegreeCoverPartition V V' j n δ huniq β hrep W L
    (degreeOfMarkedFamilyComparison V V' j n m β F L cmp) h ho hi⟩

end HodgeAtoms.Stack
