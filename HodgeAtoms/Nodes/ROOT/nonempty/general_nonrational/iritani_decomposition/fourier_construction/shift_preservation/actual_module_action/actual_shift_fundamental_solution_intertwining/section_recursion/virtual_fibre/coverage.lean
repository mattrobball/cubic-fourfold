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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.partition_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_represented
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_arrow
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.represented_common_open_geometry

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

/-- A family with fixed pushforward degree is partitioned by the represented
degrees upstairs when its open pieces detect those degrees on tests. -/
@[blueprint "HodgeAtoms.Stack.stableDegreeCoverPartition"]
theorem stableDegreeCoverPartition (V V' : SmoothProjectiveComplexVariety)
    (j : V'.over ⟶ V.over) [AlgebraicGeometry.IsClosedImmersion j.left] (n : ℕ)
    (δ : effectiveNumericalCurveClasses V'.structureMap)
    (huniq : ∀ δ', numericalInclusionPushforward j.left (Over.w j) δ' =
        numericalInclusionPushforward j.left (Over.w j) δ → δ' = δ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (hrep : β ∈ representedStableMapHomologyClasses V.over (numericalInclusionPushforward j.left (Over.w j) δ))
    (W : StackOver SC)
    (L : St[W.X] ⟶ sliceExtension (stableMapSlicePseudofunctor V'.structureMap n))
    (push : ∀ (T : Scheme.{0}) (_ : T) (x : St[W.X].obj ⟨op T⟩)
      (γ : IntegralSingularHomology 2 (ComplexPoint V'.over)),
      (let z := (L.app ⟨op T⟩).toFunctor.obj x
       (degreeStableMapProperty V' n γ).prop ⟨op z.val.base⟩ z.val.fiber.obj) →
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β)
    (h : ∀ γ, IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β →
      StackOver.Hom (stableMapDMRealization V' n γ) W)
    (ho : ∀ γ e, representableOpenImmersion St[W.X] St[(stableMapDMRealization V' n γ).X]
      (h γ e).left)
    (hi : ∀ γ e (T : Scheme.{0}) (x : St[W.X].obj ⟨op T⟩),
      let z := (L.app ⟨op T⟩).toFunctor.obj x
      ((h γ e).left.app ⟨op T⟩).toFunctor.essImage x ↔
        (degreeStableMapProperty V' n γ).prop ⟨op z.val.base⟩ z.val.fiber.obj) :
      ∃ part : ConePresentationPartition W
          {β' // β' ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)},
        ∀ x (T : Scheme.{0}) (w : W.X.toSchPseudofunctor.obj ⟨op T⟩),
          (∃ y, Nonempty (((h x.1 ((Finset.mem_filter (p := fun β' =>
            IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β' = β)).mp x.2).2).left.app ⟨op T⟩).toFunctor.obj y ≅ w)) ↔
            (part.piece x).objects.prop ⟨op T⟩ w := by
  let I := {γ // γ ∈ (representedStableMapHomologyClasses_finite V' δ).toFinset.filter (fun γ =>
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) γ = β)}
  have mem (a : I) : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) a.val = β :=
    (Finset.mem_filter.mp a.property).2
  refine conePartitionOfOpenCover W (fun a : I => (stableMapDMRealization V' n a.val).X)
    (fun a => (h a.val (mem a)).left) (fun a => ho a.val (mem a)) ?_ ?_
  · intro T hT x
    obtain ⟨t⟩ := (isSpecOfField_subsingleton hT).2
    obtain ⟨γ,hγ⟩ := stableDegreeExistsField V' n T hT ((L.app ⟨op T⟩).toFunctor.obj x)
    have e := push T t x γ hγ
    obtain ⟨y,hy⟩ := (hi γ e T x).mpr hγ
    have r := stableMapDegreeRepresentedOfFamily V V' j n δ huniq γ (e.symm ▸ hrep) T t y
    exact ⟨⟨γ,Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr r,e⟩⟩,y,hy⟩
  intro T hT a b x y e
  let w := ((h b.val (mem b)).left.app ⟨op T⟩).toFunctor.obj y
  let z := (L.app ⟨op T⟩).toFunctor.obj w
  have ha := (hi a.val (mem a) T w).mp ⟨x,e⟩
  have hb := (hi b.val (mem b) T w).mp ⟨y,⟨Iso.refl _⟩⟩
  have ht : IsSpecOfField z.val.base.left :=
    (show z.val.base.left = T from z.property).symm ▸ hT
  obtain ⟨t⟩ := (isSpecOfField_subsingleton ht).2
  exact Subtype.ext (stableMapDegree_of_arrow V' n (stableMapObjectProperty V'.structureMap n)
    (𝟙 z.val) t ha hb)

end HodgeAtoms.Stack
