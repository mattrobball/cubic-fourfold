module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.presented_along.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.products
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.curve_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.canonical_derivatives
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.base_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.center_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.blowup_reading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.mirror_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.twisted_connection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_transport.pullback_explicit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.coordinates_of_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.exists_of_scalar_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.term_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.curve_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.actual_cone_bulk_super_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.target_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.isBlowupTargetStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
namespace HodgeAtoms

set_option autoImplicit false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q

set_option backward.defeqAttrib.useBackward true in
/-- Transport of the canonical graded-completion description of a cone-bulk
completion package along an equality of packages. -/
theorem coneBulkPackage_canonicalData_transport
    {Λ : Type} [AddCommGroup Λ] (r : ℕ)
    (dd : {a : ℕ // 0 < a} → ℕ)
    (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
      @ConeBulkCompletionData ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1
        QW inferInstance degQ eQ dd)
    (h : tc = tc')
    (hd : ∃ hn : ∀ β : tc.1, 0 ≤ tc.2.2.1 β,
      tc.2.2.2 = @coneBulkGradedCompletion ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.2.2.1
        tc.1 inferInstance tc.2.1 tc.2.2.1 hn dd) :
    ∃ hn : ∀ β : tc'.1, 0 ≤ tc'.2.2.1 β,
      tc'.2.2.2 = @coneBulkGradedCompletion ℂ inferInstance (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.2.2.1
        tc'.1 inferInstance tc'.2.1 tc'.2.2.1 hn dd := by
  subst h
  exact hd

set_option backward.defeqAttrib.useBackward true in
/-- The completion package named by a target-completion equality has nonnegative
weight, and its data is the graded completion for that weight. -/
theorem finiteSlice_specialization_canonicalData
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (dd : {a : ℕ // 0 < a} → ℕ)
    (D : AddSubmonoid ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) × (Fin 3 → ℤ)))
    (degD : D →+ ℤ) (wtD : D →+ ℝ)
    (data : @ConeBulkCompletionData ℂ _ (blowupLaurent ℂ (r : ℤ)).1
      (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
      (blowupLaurent ℂ (r : ℤ)).2.2.2.1 D _ degD wtD dd)
    (hdata : blowupTargetCompletion ℂ X.over I r hr codimension _ g ω dd =
      ⟨D, degD, wtD, data⟩) :
    ∃ hn : ∀ c : D, 0 ≤ wtD c,
      (∀ c, 0 ≤ wtD c) ∧ data = @coneBulkGradedCompletion ℂ _ (blowupLaurent ℂ (r : ℤ)).1
        (blowupLaurent ℂ (r : ℤ)).2.1 (blowupLaurent ℂ (r : ℤ)).2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.1
        (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.1 (blowupLaurent ℂ (r : ℤ)).2.2.2.2.2.2.2.2.1
        D _ degD wtD hn dd := by
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : Smooth X.over.hom := X.smooth
  letI : AlgebraicGeometry.IsProjective X.over.hom := X.projective
  have hd := blowupTargetCompletion_canonicalData ℂ X.over I r hr codimension _ g ω dd
  obtain ⟨hnD, hDdata⟩ := coneBulkPackage_canonicalData_transport r dd _ _ hdata hd
  exact ⟨hnD, hnD, hDdata⟩

end HodgeAtoms
