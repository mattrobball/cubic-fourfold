module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkClass
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.equivariantBulkOdd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unitarity_zero_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.effective_curve_antidiagonal_zero
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Multiset.Sort
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Order.Antidiag.Prod

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_summands
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_restriction_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_stage_top_coefficient
public import HodgeAtoms.Nodes.def.iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.def.iritani.ordinary_fourier_solution_bulk_derivative.star_weight
public import HodgeAtoms.Nodes.def.iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_unit_pairing
public import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover.geometrically_integral_fiber_locus_dvr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional

public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.string.last.api
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.two_unstable
public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.three_point_component.api
public import HodgeAtoms.Nodes.Concepts.borel_stage_complex_orientation.api

public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.trace_injective
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.top_cap
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.cap_augmentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_sum_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist.api

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_homology_sum
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fiber_assembly
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_fibre_dimension
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_projection

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_partition
public import HodgeAtoms.Nodes.Concepts.piecewise_bf_gluing

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_string.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_mixed_realization.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data_class
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.def.chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.atlas_str_vcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public section
open Opposite
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)
open HodgeAtoms.Stack AlgebraicTopology.Singular


open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators Classical

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers


open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] stableMapObjectProperty_isClosed degreeStableMapProperty_isClosed
attribute [local irreducible] actionQuotientUnderlyingTestMarking stackActionQuotientSlicePresentation stackActionQuotientForget stableMapEquivariantChowStack
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false


open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
attribute [local instance] smallEtaleHasDerivedCategory
local notation "SC" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Composition of the smooth stack structure with a smooth scheme base preserves the absolute stack dimension. -/
theorem verticalMixedGeometry {B : Scheme.{0}} (u : B ⟶ SC) [Smooth u]
    (C : StackInGroupoids.{0}) (f : StackInGroupoids.Hom C (schemeStack B)) (d : ℤ)
    (h : SmoothAlgebraicStackOfDimension ⟨C,f⟩ d) :
    SmoothAlgebraicStackOfDimension (StackOver.mk C (f.vcomp (schemeStackMap u))) d := by
  have hatlas : ∀ A : SmoothAtlas C.toSchPseudofunctor,
      (StackOver.mk C (f.vcomp (schemeStackMap u))).atlasStr A =
        (⟨C, f⟩ : StackOver B).atlasStr A ≫ u := by
    intro A
    have hnew := vcomp_eq_schemeStackMap_atlasStr
      (B := StackOver.mk C (f.vcomp (schemeStackMap u))) A
    have hold := vcomp_eq_schemeStackMap_atlasStr (B := (⟨C, f⟩ : StackOver B)) A
    have heq : schemeStackMap ((StackOver.mk C (f.vcomp (schemeStackMap u))).atlasStr A) =
        schemeStackMap ((⟨C, f⟩ : StackOver B).atlasStr A ≫ u) := by
      calc schemeStackMap ((StackOver.mk C (f.vcomp (schemeStackMap u))).atlasStr A)
          = A.map.vcomp (f.vcomp (schemeStackMap u)) := hnew.symm
        _ = (A.map.vcomp f).vcomp (schemeStackMap u) :=
          (strongTrans_vcomp_assoc A.map f (schemeStackMap u)).symm
        _ = (schemeStackMap ((⟨C, f⟩ : StackOver B).atlasStr A)).vcomp
            (schemeStackMap u) := by rw [hold]
        _ = schemeStackMap ((⟨C, f⟩ : StackOver B).atlasStr A ≫ u) :=
          (schemeStackMap_comp_eq _ _).symm
    exact eq_of_schemeStackMap_iso (eqToIso heq)
  refine ⟨h.1, ?_, ?_⟩
  · obtain ⟨A, hA⟩ := h.2.1
    refine ⟨A, ?_⟩
    show Smooth ((StackOver.mk C (f.vcomp (schemeStackMap u))).atlasStr A)
    rw [hatlas A]
    haveI : Smooth ((⟨C, f⟩ : StackOver B).atlasStr A) := hA
    exact inferInstance
  · intro x
    have hx := h.2.2 x
    rw [hasDimensionAt_def] at hx
    rw [hasDimensionAt_def]
    obtain ⟨A, hLFT, w, φ, R, ξ, hξ, a, b, ha, hb, hd⟩ := hx
    refine ⟨A, ?_, w, φ, R, ξ, hξ, a, b, ha, hb, hd⟩
    rw [hatlas A]
    haveI : LocallyOfFiniteType ((⟨C, f⟩ : StackOver B).atlasStr A) := hLFT
    exact inferInstance
end HodgeAtoms
