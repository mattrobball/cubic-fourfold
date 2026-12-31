module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_bulk_center_reading

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_statement

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.horizontal

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.master_columns
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.regular_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.projected_cochain
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.bulk_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.divisor_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.regular_product.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.word_center_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.connections.cochain_bases
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.euler_part.betti_round_trip
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback
import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_reindex.api
import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.poincare_basis.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexPointULiftToBetti.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.«def».iritani.master_degree_two_character.line_bundle_chern_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_surj
public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj BigOperators Classical DirectSum TensorProduct
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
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

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Sing[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n
local notation "Ord[" Y "]" => OrdinaryCohomologyRing (ComplexPoint (Y).over) ℂ
local notation "Cur[" Y "]" => effectiveNumericalCurveClasses (Y).structureMap

attribute [local irreducible] Scheme.IdealSheafData.blowUp quantumPoincareBasis
/-- Compute all center coefficients from the inverse chart readings. -/
theorem finiteSlice_center_coefficients :
    ∀ (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)),
    let cn := masterCenterNormalData X I r hr codimension
    let betti (Y : SmoothProjectiveComplexVariety) : Sing[Y] ≃ₗ[ℂ] Ord[Y] :=
      DirectSum.congrLinearEquiv fun n =>
        (cochainModelComparison ℂ (TopCat.of (ComplexPoint Y.over)) n).toLinearEquiv
    ∀ {ιZ : ℕ → Type} [Fintype (Σ q, ιZ q)]
      (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
      {D : Type} [AddCommMonoid D] {Λ J : Type} [AddCommGroup Λ] [LinearOrder J]
      {degD : D →+ ℤ} {wtD : D →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} {du : ℤ}
      (laur : LaurentGradedCompletionData ℂ 2 du)
      (data : @ConeBulkCompletionData ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _ degD wtD d),
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    let Bulk := ({a : {a : ℕ // 0 < a} // Even (d a)} →₀ ℕ) ×
      Finset {a : {a : ℕ // 0 < a} // Odd (d a)}
    ∀ {Rₐ : Type}
      (e : Rₐ → ↥(@coneBulkCompletedAlgebra ℂ _ laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1 D _
        degD wtD d data)) (cf : D → Bulk → Rₐ → laur.carrier)
      (hcf : ∀ (β : D) (ν : Bulk) (x : Rₐ), coneBulkCoefficient data β ν (e x) = cf β ν x)
      (sign : Bulk → ℤ) (exponent : Bulk → (J →₀ ℕ)) (val : D → Λ)
      (θ : J → ℤ) (enumPF : J ≃ {a : ℕ // 0 < a})
      (hsign : ∀ ν, sign ν =
        bulkKoszulSign θ ((ν.2.sort (· ≤ ·)).map (fun n => enumPF.symm n.val)).get)
      (v : Λ × ℤ → (J →₀ ℕ) → Polynomial (Ord[cn.1]))
      (x : (Σ q, ιZ q) → Rₐ)
      (hy : ∀ (β : D) (ν : Bulk) (z : ℕ) (k : ℤ) (i : Σ q, ιZ q),
        laur.presentation.coefficient z k (cf β ν (x i)) =
          sign ν • (bZ i.1).repr (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.inv)
            ((v (val β, k) (exponent ν)).coeff z) i.1) i.2),
    let basisZ (i : Σ q, ιZ q) :
        ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) n :=
      DirectSum.of (fun q => ↥(Singular.Cohomology ℂ (TopCat.of (ComplexPoint cn.1.over)) q)) i.1
        ((cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) i.1).inv.hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) i.1).hom (bZ i.1 i.2)))
    let R := coneBulkCompletedAlgebra data
    Function.Injective val →
    (∀ j, θ j = 2 - (d (enumPF j) : ℤ)) →
    (∀ ν, exponent ν = ν.1.sum (fun i m => Finsupp.single (enumPF.symm i.val) m) +
        ∑ i ∈ ν.2, Finsupp.single (enumPF.symm i.val) 1) →
    (∀ l m, l.1 ∉ Set.range val ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → v l m = 0) →
    ∀ l m n, (v l m).coeff n = tensorCoefficient (betti cn.1).toLinearMap
      (productCoeffLinear laur data (@AlgEquiv.refl ℂ ↥R _ _ _) val enumPF n l m)
      ((TensorProduct.comm ℂ Sing[cn.1] R).symm (∑ i, e (x i) ⊗ₜ[ℂ] basisZ i)) := by
  intro X I _ _ r hr codimension cn betti ιZ _ bZ D _ Λ J _ _ degD wtD d du laur data Bulk Rₐ
    e cf hcf sign exponent val θ enumPF hsign v x hy basisZ R hinj hθ hexp hsupp
  have hr0 := finiteSlice_word_divisor_center_reading_aux X I r hr codimension bZ laur data
    e cf hcf sign exponent val θ enumPF hsign v x hy
  refine finiteSlice_center_frame laur data (@AlgEquiv.refl ℂ ↥R _ _ _) val enumPF hinj θ hθ
    (betti cn.1).toLinearMap basisZ (fun i => e (x i)) (fun i => e (x i)) (fun _ => rfl)
    v hsupp ?_
  intro β ν n k
  have hh := hr0 β ν n k
  rw [hexp ν, hsign ν] at hh
  exact hh

end HodgeAtoms
