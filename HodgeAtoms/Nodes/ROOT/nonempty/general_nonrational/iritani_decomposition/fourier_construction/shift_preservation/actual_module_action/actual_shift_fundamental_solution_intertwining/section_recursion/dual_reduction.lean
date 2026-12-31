module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty
public import HodgeAtoms.Nodes.«def».iritani.master_effective_ordinary_coordinate
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
public import HodgeAtoms.Nodes.«def».iritani.master_section_and_maximal_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_support
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.classes
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_master_component
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.represented_stable_map_homology_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_component_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_bundles
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_point_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_dual_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.constant_rigid
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_schemes.curve_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.fixed_point.api
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_eq
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Integral
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.Algebra.DualNumber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexProjectiveSpace AlgebraicTopology.Singular CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped MonObj Bicategory Pseudofunctor.StrongTrans TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 S)

/-- Restriction of a stable map to a section of its base retains the
evaluation formulas and the morphism to the original variety. -/
theorem seidelDualReduction (Y : SmoothProjectiveComplexVariety)
    (s : IntegralSingularHomology 2 (ComplexPoint Y.over))
    {D : Scheme.{0}} (σ : D ⟶ S) [LocallyOfFiniteType σ]
    (red : S ⟶ D) (hr : red ≫ σ = 𝟙 S) :
    letI := degreeStableMapProperty_isClosed Y 2 s
    letI : LocallyOfFiniteType (Over.mk σ).hom := inferInstanceAs (LocallyOfFiniteType σ)
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ (g : Stack.GenusZeroStableMap Y.over 2 s (Over.mk σ))
      (qg : (degreeStableMapProperty Y 2 s).fullsubcategory.obj ⟨op (Over.mk σ)⟩),
      g.toStableMap.obj.of.obj = qg.obj.of.obj →
      ∃ fr : Stack.GenusZeroStableMap Y.over 2 s pt₀,
        (∀ j, fr.toStableMap.obj.of.obj.ev j ≫
            Limits.pullback.fst Y.structureMap (𝟙 S) =
          red ≫ (g.toStableMap.obj.of.obj.ev j ≫ Limits.pullback.fst Y.structureMap σ)) ∧
        ∃ u : fr.toStableMap.obj.of.obj.curve.total ≅
            Limits.pullback g.toStableMap.obj.of.obj.curve.toBase red,
          fr.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap (𝟙 S) =
            u.hom ≫ Limits.pullback.fst g.toStableMap.obj.of.obj.curve.toBase red ≫
              g.toStableMap.obj.of.obj.map ≫ Limits.pullback.fst Y.structureMap σ := by
    letI := degreeStableMapProperty_isClosed Y 2 s
    letI : LocallyOfFiniteType (Over.mk σ).hom := inferInstanceAs (LocallyOfFiniteType σ)
    letI : LocallyOfFiniteType (pt₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    let aRed : pt₀ ⟶ Over.mk σ := Over.homMk red hr
    intro g qg hg
    let qr := ((markedMapSlicePseudofunctor Y.over.hom 2).map
      aRed.op.toLoc).toFunctor.obj qg.obj
    have hqr_prop : (degreeStableMapProperty Y 2 s).prop ⟨op pt₀⟩ qr :=
      CategoryTheory.Pseudofunctor.ObjectProperty.IsClosedUnderMapObj.map_obj _
        qg.property aRed.op.toLoc
    have hd := degreeStableMapProperty_degree hqr_prop
    have hs := degreeStableMapProperty_stable hqr_prop
    let _ := smoothProjectiveComplexVariety_isGrothendieckProjective Y
    have hc := markedMapDegreeLocus_eq_univ_of_prop Y.scheme
      Y.structureMap 2 pt₀ qr s hd
    refine ⟨⟨⟨qr, hs⟩, hc⟩, fun j => ?_, ?_⟩
    · rw [hg]
      simp [qr, markedMapPull, PrestableMap.pullbackFunctor, PrestableMap.postcompFunctor,
        markedMapSlicePseudofunctor_map_obj]
      rfl
    · rw [hg]
      refine ⟨Iso.refl _, ?_⟩
      rw [Iso.refl_hom, Category.id_comp]
      exact HilbertGraph.markedMapPull_map_fst Y.structureMap 2 aRed qg.obj

end HodgeAtoms
