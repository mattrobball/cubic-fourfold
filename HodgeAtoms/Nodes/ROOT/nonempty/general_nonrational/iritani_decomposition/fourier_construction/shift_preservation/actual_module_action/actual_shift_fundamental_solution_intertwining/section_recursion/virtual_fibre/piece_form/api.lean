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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.base_factor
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

theorem degreeVerticalComparison (V : SmoothProjectiveComplexVariety)
    {B : Scheme.{0}} (p : V.scheme ⟶ B) (b : B ⟶ SC)
    (hp : p ≫ b = V.structureMap) (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (Φ : St[(stableMapDMRealization V n β).X] ⟶ sliceExtension (stableMapSlicePseudofunctor p n)) :
    IsVerticalForm V p b hp n m β Φ ↔
      MarkedFamilyComparison (stableMapObjectProperty p n) (degreeStableMapProperty V n β)
        Φ (degreeAsSlice V n β (𝟙 _)) (𝟙 _) :=
  verticalForm_iff_comparison V p b hp n m β Φ

/-- On a fixed-degree piece the lift to the smaller target is in vertical
form and is isomorphic to any other such form. -/
@[blueprint "HodgeAtoms.Stack.degreePieceVertical"]
theorem degreePieceVertical (V V' : SmoothProjectiveComplexVariety)
    {B' : Scheme.{0}} (p' : V'.scheme ⟶ B') (b : B' ⟶ SC)
    (hp' : p' ≫ b = V'.structureMap) (j : V'.over ⟶ V.over) [Mono j.left]
    (n : ℕ) (m : Fin n)
    (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (γ : IntegralSingularHomology 2 (ComplexPoint V'.over))
    {X : SchPseudofunctor.{0}}
    (f : X ⟶ St[(stableMapDMRealization V n β).X])
    (a : X ⟶ sliceExtension (stableMapSlicePseudofunctor p' n))
    (c : MarkedFamilyComparison (degreeStableMapProperty V n β) (stableMapObjectProperty p' n)
      (degreeAsSlice V n β f) a j.left)
    (h : St[(stableMapDMRealization V' n γ).X] ⟶ X)
    (k : degreeMapComparison V V' j n β γ (h ≫ f)) :
    IsVerticalForm V' p' b hp' n m γ (h ≫ a) ∧
    ∀ Φ', IsVerticalForm V' p' b hp' n m γ Φ' → Nonempty (h ≫ a ≅ Φ') := by
  unfold degreeMapComparison at k
  have ch := (c.precomp h).cancel k (Category.id_comp j.left)
  refine ⟨(degreeVerticalComparison V' p' b hp' n m γ _).mpr ch, ?_⟩
  intro Φ' hΦ'
  have d := (degreeVerticalComparison V' p' b hp' n m γ _).mp hΦ'
  exact (MarkedFamilyComparison.iso_iff (stableMapObjectProperty p' n) m (h ≫ a) Φ').mp
    (ch.comp (d.swap m) (Category.id_comp _))

end HodgeAtoms.Stack
