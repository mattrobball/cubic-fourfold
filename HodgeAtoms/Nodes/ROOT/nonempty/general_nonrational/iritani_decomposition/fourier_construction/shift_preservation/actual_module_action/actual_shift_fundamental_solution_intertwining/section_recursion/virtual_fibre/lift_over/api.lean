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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_piece
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.lift_stack.api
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

noncomputable def degreeSource (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) {Y : SchPseudofunctor.{0}}
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ Y) :
    sliceExtension (degreeStableMapProperty V n β).fullsubcategory ⟶ Y := Φ

theorem degreeSource_comp (V : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over)) {X Y : SchPseudofunctor.{0}}
    (f : X ⟶ St[(stableMapDMRealization V n β).X])
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ Y) :
    Nonempty (degreeAsSlice V n β f ≫ degreeSource V n β Φ ≅ f ≫ Φ) :=
  ⟨Iso.refl _⟩

/-- A family over the base-change square lifts to the smaller target, with
its comparison cell expressed on the original degree stack. -/
@[blueprint "HodgeAtoms.Stack.stableMapVerticalLiftOver"]
theorem stableMapVerticalLiftOver {B B' : Scheme.{0}} (b₀ : B ⟶ SC)
    (i : B' ⟶ B) [Mono i] (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap) (p' : V'.scheme ⟶ B')
    (u : V'.scheme ⟶ V.scheme) [Mono u] (sq : IsPullback u p' p i)
    (n : ℕ) (m : Fin n) (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (α : sliceExtension (stableMapSlicePseudofunctor p' n) ⟶
      sliceExtension (stableMapSlicePseudofunctor p n))
    (hα : IsStableMapTargetChange (Over.mk p) (Over.mk p') i u n α)
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (hv : IsVerticalForm V p b₀ hp n m β Φ)
    {X : SchPseudofunctor.{0}} (f : X ⟶ St[(stableMapDMRealization V n β).X])
    (ff : ∀ T, (f.app T).toFunctor.Full ∧ (f.app T).toFunctor.Faithful)
    (s : X ⟶ St[schemeStack B'])
    (t : St[(stableMapDMRealization V n β).X] ⟶ St[schemeStack B])
    (ht : Nonempty (Φ ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ t))
    (e : f ≫ t ≅ s ≫ schemeStackMap i) :
    ∃ a : X ⟶ sliceExtension (stableMapSlicePseudofunctor p' n),
      Nonempty (a ≫ α ≅ f ≫ Φ) ∧
      (∀ T, (a.app T).toFunctor.Full ∧ (a.app T).toFunctor.Faithful) ∧
      MarkedFamilyComparison (degreeStableMapProperty V n β) (stableMapObjectProperty p' n)
        (degreeAsSlice V n β f) a u := by
  let d := (degreeSource_comp V n β f Φ).some
  let l := sliceToBase (stableMapSlicePseudofunctor p n)
  let g := whiskerRightIso d l ≪≫ (α_ f Φ l) ≪≫ whiskerLeftIso f ht.some ≪≫ e
  obtain ⟨a,⟨ea⟩,fa,c⟩ := stableMapVerticalLiftStack b₀ i V V' p hp p' u sq n m β α hα
    (degreeSource V n β Φ) hv f ff s g
  exact ⟨a,⟨ea ≪≫ d⟩,fa,c⟩

end HodgeAtoms.Stack
