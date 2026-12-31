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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.change_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.change_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.base_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.degree_image.api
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

theorem markedLiftComparison {X : SchPseudofunctor.{0}} {n : ℕ}
    {B C D Y Z : Scheme.{0}} {p : Y ⟶ B} {q : Z ⟶ C} {r : Y ⟶ D}
    {P : (markedMapSlicePseudofunctor p n).ObjectProperty} [P.IsClosedUnderMapObj]
    {Q : (markedMapSlicePseudofunctor q n).ObjectProperty} [Q.IsClosedUnderMapObj]
    {R : (markedMapSlicePseudofunctor r n).ObjectProperty} [R.IsClosedUnderMapObj]
    {u : Z ⟶ Y} {Φ : sliceExtension R.fullsubcategory ⟶ sliceExtension P.fullsubcategory}
    {α : sliceExtension Q.fullsubcategory ⟶ sliceExtension P.fullsubcategory}
    (m : Fin n) (c : MarkedFamilyComparison P R Φ (𝟙 _) (𝟙 _))
    (k : MarkedFamilyComparison P Q α (𝟙 _) u)
    (f : X ⟶ sliceExtension R.fullsubcategory) (a : X ⟶ sliceExtension Q.fullsubcategory)
    (ea : a ≫ α ≅ f ≫ Φ) : MarkedFamilyComparison R Q f a u := by
  have d := (MarkedFamilyComparison.iso_iff P m (f ≫ Φ) (a ≫ α)).mpr ⟨ea.symm⟩
  exact ((c.pull m f).swap m).comp (d.comp (k.pull m a) (Category.comp_id u)) (Category.comp_id u)

/-- A fully faithful family over the smaller base lifts through target change,
with the prescribed comparison of marked curves. -/
@[blueprint "HodgeAtoms.Stack.stableMapVerticalLift"]
theorem stableMapVerticalLift {B B' : Scheme.{0}} (b₀ : B ⟶ SC)
    (i : B' ⟶ B) [Mono i] (V V' : SmoothProjectiveComplexVariety)
    (p : V.scheme ⟶ B) (hp : p ≫ b₀ = V.structureMap) (p' : V'.scheme ⟶ B')
    (u : V'.scheme ⟶ V.scheme) [Mono u] (sq : IsPullback u p' p i)
    (n : ℕ) (m : Fin n) (β : IntegralSingularHomology 2 (ComplexPoint V.over))
    (α : sliceExtension (stableMapSlicePseudofunctor p' n) ⟶
      sliceExtension (stableMapSlicePseudofunctor p n))
    (hα : IsStableMapTargetChange (Over.mk p) (Over.mk p') i u n α)
    (Φ : sliceExtension (degreeStableMapProperty V n β).fullsubcategory ⟶ sliceExtension (stableMapSlicePseudofunctor p n))
    (hv : IsVerticalForm V p b₀ hp n m β Φ)
    {X : SchPseudofunctor.{0}} (f : X ⟶ sliceExtension (degreeStableMapProperty V n β).fullsubcategory)
    (ff : ∀ T, (f.app T).toFunctor.Full ∧ (f.app T).toFunctor.Faithful)
    (s : X ⟶ St[schemeStack B'])
    (e : (f ≫ Φ) ≫ sliceToBase (stableMapSlicePseudofunctor p n) ≅ s ≫ schemeStackMap i) :
    ∃ a : X ⟶ sliceExtension (stableMapSlicePseudofunctor p' n),
      Nonempty (a ≫ α ≅ f ≫ Φ) ∧
      (∀ T, (a.app T).toFunctor.Full ∧ (a.app T).toFunctor.Faithful) ∧
      MarkedFamilyComparison (degreeStableMapProperty V n β) (stableMapObjectProperty p' n)
        f a u := by
  obtain ⟨a,⟨ea⟩⟩ := stableMapTargetChange_lift i V V' p p' u sq n α hα (f ≫ Φ) s e
  refine ⟨a,⟨ea⟩,fullFaithfulOfCompositeIso a α (f ≫ Φ) ?_ ?_ ea,?_⟩
  · exact fun T => ((stableMapTargetChange_image i V V' p p' u sq n α hα).1 T.as.unop).2
  · intro T
    have := (ff T).1
    have := (ff T).2
    have := (IsVerticalForm.fullyFaithful V n β Φ hv T).1
    have := (IsVerticalForm.fullyFaithful V n β Φ hv T).2
    exact ⟨inferInstanceAs ((f.app T).toFunctor ⋙ (Φ.app T).toFunctor).Full,
      inferInstanceAs ((f.app T).toFunctor ⋙ (Φ.app T).toFunctor).Faithful⟩
  exact markedLiftComparison m ((verticalForm_iff_comparison V p b₀ hp n m β Φ).mp hv)
    (IsStableMapTargetChange.familyComparison hα) f a ea

end HodgeAtoms.Stack
