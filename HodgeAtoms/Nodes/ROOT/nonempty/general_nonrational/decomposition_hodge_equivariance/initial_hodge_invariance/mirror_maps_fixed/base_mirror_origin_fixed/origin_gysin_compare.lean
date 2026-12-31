module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.geometric_fourier_unit_factorization
public import HodgeAtoms.Nodes.«def».iritani.iritani_base_euler_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.correlator_invariant.comparison_insertion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.bulk_correlator_insertion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1.api.cochain_cup_compatibility.rationalCohomologyTauCetiEquiv_cup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_algebraic_chern_piece
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.chern_cycle_classes_fixed_normal_chern_identification.complexification
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lieberman.complexify.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.actual_cohomology_coefficient_ulift_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.center_variety.smooth_connected_projective.closed_subscheme_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.gysin_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.initial_hodge_invariance.mirror_maps_fixed.center_hodge_ring_action

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular
open HodgeAtoms.TwistInvariance
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots

namespace HodgeAtoms

set_option cleanup.letToHave false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

set_option linter.style.haveILetI false in
/-- Rational-to-complex comparison carries the rational Gysin map to the complex one. -/
theorem baseHodgeGysin_compare
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (n r : ℕ) [SmoothOfRelativeDimension n X.over.hom]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) :
    let cn := masterCenterNormalData X I r hr codimension
    let iotaTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint X.over) :=
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ Over.homMk I.subschemeι rfl))
    letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
      change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
      infer_instance
    letI := complexChartRealCharts n (ComplexPoint X.over)
    letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
    let oX := complexChartTauOrientationData n (ComplexPoint X.over)
    let oZ := complexChartTauOrientationData (n - r) (ComplexPoint cn.1.over)
    let HX := OrdinaryCohomologyRing (ComplexPoint X.over) ℂ
    let HC := OrdinaryCohomologyRing (ComplexPoint cn.1.over) ℂ
    let gysOrd : HC →ₗ[ℂ] HX :=
      DirectSum.toModule ℂ ℕ _ fun k =>
        (DirectSum.lof ℂ ℕ _ (k + 2 * r)).comp
          (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
    let VC := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) d : Type)
    let VX := ⨁ d : ℕ, (Cohomology ℚ (TopCat.of (ComplexPoint X.over)) d : Type)
    let compareX : (ℂ ⊗[ℚ] VX) ≃ₗ[ℂ] HX :=
      (eulerBettiComparison X).trans (complexBettiToTauCeti (TopCat.of (ComplexPoint X.over)))
    let compareZ : (ℂ ⊗[ℚ] VC) ≃ₗ[ℂ] HC :=
      (eulerBettiComparison cn.1).trans (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over)))
    let gysQ : VC →ₗ[ℚ] VX :=
      DirectSum.toModule ℚ ℕ VX fun k =>
        (DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint X.over)) j) (k + 2 * r)).comp
          (complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
            (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop k (k + 2 * r) (by omega))
    ∀ v : ℂ ⊗[ℚ] VC, compareX (gysQ.baseChange ℂ v) = gysOrd (compareZ v) := by
  intro cn iotaTop oX oZ HX HC gysOrd VC VX compareX compareZ gysQ v
  letI : SmoothOfRelativeDimension (n - r) cn.1.over.hom := by
    change SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ X.over.hom)
    infer_instance
  letI := complexChartRealCharts n (ComplexPoint X.over)
  letI := complexChartRealCharts (n - r) (ComplexPoint cn.1.over)
  have hctw : ∀ {W : Type} [AddCommMonoid W] [Module ℚ W] (c : ℂ) (b : W),
      (c ⊗ₜ[ℚ] b) = c • ((1 : ℂ) ⊗ₜ[ℚ] b) := fun c b => by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have htc : ∀ (T : TopCat.{0}) (m : ℕ) (x : Cohomology ℚ T m),
      rationalToComplexCohomology T m (rationalCohomologyTauCetiEquiv T m x) =
        rationalToComplexComparison T m x := fun T m x =>
    (rationalToComplexComparison_apply T m x).symm
  have key : ∀ a : VC, (compareX) (1 ⊗ₜ[ℚ] gysQ a) = gysOrd (compareZ (1 ⊗ₜ[ℚ] a)) := by
    intro a
    refine DirectSum.induction_on a ?_ ?_ ?_
    · simp only [map_zero, TensorProduct.tmul_zero]
    · intro k x
      have hL : gysQ (DirectSum.of (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) d : Type)) k x) =
          DirectSum.lof ℚ ℕ (fun j => Cohomology ℚ (TopCat.of (ComplexPoint X.over)) j) (k + 2 * r)
            (complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
              (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop
              k (k + 2 * r) (by omega) x) := by
        show (DirectSum.toModule ℚ ℕ VX _) (DirectSum.of (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) d : Type)) k x) = _
        rw [← DirectSum.lof_eq_of ℚ ℕ _ k _, DirectSum.toModule_lof, LinearMap.comp_apply,
          DirectSum.lof_eq_of]
      have hR : compareZ (1 ⊗ₜ[ℚ] DirectSum.of _ k x) =
          DirectSum.of (fun d => ↥((TopCat.of (ComplexPoint cn.1.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) k (rationalToComplexCohomology (TopCat.of (ComplexPoint cn.1.over)) k
            (rationalCohomologyTauCetiEquiv (TopCat.of (ComplexPoint cn.1.over)) k x)) := by
        show (complexBettiToTauCeti _) ((eulerBettiComparison cn.1)
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) d : Type)) k x)) = _
        rw [compareZ_one_tmul cn.1, DirectSum.map_of, DirectSum.map_of]
        rfl
      have hL' : compareX (1 ⊗ₜ[ℚ] gysQ (DirectSum.of (fun d => (Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) d : Type)) k x)) =
          DirectSum.of (fun d => ↥((TopCat.of (ComplexPoint X.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) (k + 2 * r)
            (rationalToComplexCohomology (TopCat.of (ComplexPoint X.over)) (k + 2 * r)
              (rationalCohomologyTauCetiEquiv (TopCat.of (ComplexPoint X.over)) (k + 2 * r)
                (complexOrientedGysinPushforwardNat ℚ (2 * (n - r)) (2 * n)
                  (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop
                  k (k + 2 * r) (by omega) x))) := by
        rw [hL, DirectSum.lof_eq_of]
        show (complexBettiToTauCeti _) ((eulerBettiComparison X)
          ((1 : ℂ) ⊗ₜ[ℚ] DirectSum.of (fun j => (Cohomology ℚ (TopCat.of (ComplexPoint X.over)) j : Type)) (k + 2 * r) _)) = _
        rw [compareZ_one_tmul X, DirectSum.map_of, DirectSum.map_of]
        rfl
      have hR' : gysOrd (compareZ (1 ⊗ₜ[ℚ] DirectSum.of _ k x)) =
          DirectSum.of (fun d => ↥((TopCat.of (ComplexPoint X.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d)) (k + 2 * r)
            (bettiOrientedGysinPushforward ℂ (2 * (n - r)) (2 * n)
              (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop
              k (k + 2 * r) (by omega)
              (rationalToComplexCohomology (TopCat.of (ComplexPoint cn.1.over)) k
                (rationalCohomologyTauCetiEquiv (TopCat.of (ComplexPoint cn.1.over)) k x))) := by
        rw [hR]
        show (DirectSum.toModule ℂ ℕ _ _) (DirectSum.of _ k _) = _
        rw [← DirectSum.lof_eq_of ℂ ℕ _ k _, DirectSum.toModule_lof, LinearMap.comp_apply,
          DirectSum.lof_eq_of]
      rw [hL', hR']
      congr 1
      rw [htc (TopCat.of (ComplexPoint X.over)) (k + 2 * r),
        rationalToComplexComparison_complexOrientedGysinPushforwardNat
          (2 * (n - r)) (2 * n) (ComplexPoint cn.1.over) (ComplexPoint X.over) oZ oX iotaTop
          k (k + 2 * r) (by omega) x,
        htc (TopCat.of (ComplexPoint cn.1.over)) k]
    · intro x₁ x₂ h₁ h₂
      show compareX (1 ⊗ₜ[ℚ] gysQ (x₁ + x₂)) = gysOrd (compareZ (1 ⊗ₜ[ℚ] (x₁ + x₂)))
      rw [map_add gysQ, TensorProduct.tmul_add, map_add compareX, h₁, h₂,
        TensorProduct.tmul_add, map_add compareZ, map_add gysOrd]
  refine TensorProduct.inductionOn v ?_ ?_
  · intro c a
    show compareX (gysQ.baseChange ℂ (c ⊗ₜ[ℚ] a)) = gysOrd (compareZ (c ⊗ₜ[ℚ] a))
    rw [LinearMap.baseChange_tmul, hctw c (gysQ a), map_smul, key a, ← map_smul, ← map_smul,
      ← hctw c a]
  · intro v₁ v₂ h₁ h₂
    show compareX (gysQ.baseChange ℂ (v₁ + v₂)) = gysOrd (compareZ (v₁ + v₂))
    simp only [map_add, h₁, h₂]

-- NEW: the four open lemmas and the assembly

end HodgeAtoms
