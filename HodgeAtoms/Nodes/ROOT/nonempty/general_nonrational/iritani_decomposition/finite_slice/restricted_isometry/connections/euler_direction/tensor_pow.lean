module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.decomposition_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.pulled_back_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_connection_formulas.vertical_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.ordinary_value.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.degree_two_center_specialization.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_degree_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.kappa_transport
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.component_curve_pairing
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.lattice_degree
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.euler_class.complexified_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.divisor_directions.child4_weights.api
import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction.api
import HodgeAtoms.Nodes.«def».iritani.borel_component_restriction
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.lattice_independent_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.source_map_injective.blowup_canonical_det_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.chern_class_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_trivial
import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class.line_complex_class
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.masterExceptionalDivisorClass.complex_integral_class
import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic
import HodgeAtoms.Nodes.«def».iritani.master_blowup_stable_map_target.dimensions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_dimension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.fixed_component_coordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.betti_weil.betti_global_sections
import HodgeAtoms.Nodes.«def».iritani.master_effective_degree.product_tangent.pullback_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.sheaf_toModules_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.curry_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.additivity

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.source_map_injective
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n

set_option cleanup.letToHave false

/-- The first Chern class of a tensor power is the corresponding multiple of the
first Chern class. -/
theorem finiteSlice_euler_tensorPow_c1
    {Y : Over (Spec (CommRingCat.of ℂ))} (d : ℕ)
    [SmoothOfRelativeDimension d Y.hom] [T2Space (ComplexPoint Y)]
    [SecondCountableTopology (ComplexPoint Y)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) (n : ℕ) :
    algebraicLineBundleFirstChernClass Y d (TauCeti.tensorPow L n) =
      (n : ℤ) • algebraicLineBundleFirstChernClass Y d L := by
  induction n with
  | zero =>
    rw [algebraicLineBundleFirstChernClass_of_iso _ _
        ⟨(SheafOfModules.isInvertible Y.left).ι.mapIso
          (eqToIso (TauCeti.tensorPow_zero L) ≪≫
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivialIsoTensorUnit Y.left).symm)⟩,
      algebraicLineBundleFirstChernClass_trivial, Nat.cast_zero, zero_smul]
  | succ n ih =>
    rw [show n + 1 = 1 + n from Nat.add_comm n 1,
      algebraicLineBundleFirstChernClass_of_iso _ _
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.nonempty_tensorPow_add_iso L 1 n),
      algebraicLineBundleFirstChernClass_tensor,
      algebraicLineBundleFirstChernClass_of_iso _ _
        ⟨eqToIso (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorPow_obj L 1) ≪≫
          eqToIso (TauCeti.tensorPow_succ L.obj 0) ≪≫
          eqToIso (congrArg (fun Z => L.obj ⊗ Z) (TauCeti.tensorPow_zero L.obj)) ≪≫
          CategoryTheory.MonoidalCategory.rightUnitor L.obj⟩, ih,
      Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_comm]

end HodgeAtoms
