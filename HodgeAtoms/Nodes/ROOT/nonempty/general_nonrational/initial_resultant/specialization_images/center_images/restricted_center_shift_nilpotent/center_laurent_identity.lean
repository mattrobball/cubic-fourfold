module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.scalar_extension_matrix
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.base_map_injective.base_submersion.coefficient_landing.novikov_image
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.RingTheory.MvPowerSeries.PiTopology
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.LaurentSeries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property.hodge_of_ambient
public import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_coefficient_map_public.IsTranslatedEulerCoefficientMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.scalar_extension_matrix_of_invariant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_columns_theorem
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.restricted_euler_class_origin_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.origin_cup_general_column
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.center_images.restricted_center_shift_nilpotent.center_unit_novikov_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_resultant.specialization_images.translated_map_origin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_nilpotent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_matrix_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.degree_zero_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.nilpotent_of_entries
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.zero_restriction_graded.degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_order_filtration_public.laurentOrderFiltration.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.laurent_coefficient_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.evaluated_cup_at_zero.basis_product_zero_restriction.center_curve_nonzero
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MvPowerSeries.WithPiTopology
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry BigOperators
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

/-- If an element `rho0` of `blowupLaurent ℂ r` is homogeneous of degree two, lies in the
`z`-free subalgebra, and its sum with `(r - 1)` times `lam` has Laurent order at least
`s / (r - 1)`, where `lam` is the first Fourier initial scalar, then
`rho0 = -(r - 1) * lam`. -/
theorem laurent_identity_of_order
    (r j : ℕ) (hr : 2 ≤ r)
    (lam ρ0 : (blowupLaurent ℂ (r : ℤ)).1)
    (hlam_eq : lam = (fourierInitialScalars r j hr (blowupLaurent ℂ (r : ℤ))).1)
    (hρ_grad : ρ0 ∈ (blowupLaurent ℂ (r : ℤ)).grading 2)
    (hρ_zfree : ρ0 ∈ blowupLaurentZFree ℂ (r : ℤ))
    (hinit_j : ρ0 + ((r : ℂ) - 1) • lam ∈
      laurentOrderFiltration (blowupLaurent ℂ (r : ℤ))
        (((ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℕ) : ℤ) /
          ((r : ℤ) - 1))) :
    (∀ q : ℤ,
      (blowupLaurent ℂ (r : ℤ)).2.2.2.2.1.2.2 0 q lam =
        if q = -((((ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr) : ℕ) : ℤ)) /
            ((r : ℤ) - 1))
        then lambdaPhase r j else 0) ∧
    ρ0 = -((r : (blowupLaurent ℂ (r : ℤ)).1) - 1) * lam := by
  let Lr := blowupLaurent ℂ (r : ℤ)
  let s : ℕ := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
  have hd : (r : ℤ) - 1 ≠ 0 := by omega
  have hs_eq : (s : ℤ) =
      if Even (r : ℤ) then (r : ℤ) - 1 else 2 * ((r : ℤ) - 1) := by
    dsimp only [s]
    exact ramificationIndex_natCast (r : ℤ) (Int.ofNat_le.mpr hr)
  have hkdeg_pos : (-((s : ℤ) / ((r : ℤ) - 1))) *
        (if Even (r : ℤ) then (-2 : ℤ) else -1) = 2 ∧
      0 < (s : ℤ) / ((r : ℤ) - 1) := by
    by_cases he : Even (r : ℤ)
    · have hs : (s : ℤ) = (r : ℤ) - 1 := by rw [hs_eq, if_pos he]
      have hm : (s : ℤ) / ((r : ℤ) - 1) = 1 := by rw [hs, Int.ediv_self hd]
      constructor
      · rw [if_pos he, hm]; norm_num
      · rw [hm]; norm_num
    · have hs : (s : ℤ) = 2 * ((r : ℤ) - 1) := by rw [hs_eq, if_neg he]
      have hm : (s : ℤ) / ((r : ℤ) - 1) = 2 := by
        rw [hs, Int.mul_ediv_cancel 2 hd]
      constructor
      · rw [if_neg he, hm]; norm_num
      · rw [hm]; norm_num
  have hkdeg := hkdeg_pos.1
  have hm_pos := hkdeg_pos.2
  have hdeg_ne : (if Even (r : ℤ) then (-2 : ℤ) else -1) ≠ 0 := by
    split_ifs <;> omega
  have hlamcoeff : ∀ q : ℤ,
      Lr.2.2.2.2.1.2.2 0 q lam =
        if q = -((s : ℤ) / ((r : ℤ) - 1)) then lambdaPhase r j else 0 := by
    intro q
    rw [hlam_eq]
    simpa only [Lr, blowupLaurent, s] using
      fourierInitialScalars_fst_laurentCoeff r j hr Lr q
  have hlam_high_coeff : ∀ (jn : ℕ) (k' : ℤ),
      Lr.presentation.coefficient jn k' lam =
        (((algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) (lambdaPhase r j) *
          LaurentPolynomial.T (-((s : ℤ) / ((r : ℤ) - 1)))).coeff k').coeff jn) := by
    intro jn k'
    rw [hlam_eq]
    let q : LaurentPolynomial (Polynomial ℂ) :=
      algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) (lambdaPhase r j) *
        LaurentPolynomial.T (-((s : ℤ) / ((r : ℤ) - 1)))
    have hq : (fourierInitialScalars r j hr Lr).1 =
        Lr.presentation.polynomialMap q := by
      have hdef := fourierInitialScalars_def r j hr Lr
      exact congrArg Prod.fst hdef
    rw [hq]
    exact coefficient_polynomialMap (degA := if Even (r : ℤ) then (-2 : ℤ) else -1)
      (by split_ifs <;> omega) Lr.presentation q jn k'
  have hdiff_zero : ρ0 + ((r : ℂ) - 1) • lam = 0 := by
    apply Lr.presentation.eq_zero_of_coefficient
    intro jn k'
    by_cases hjn : jn = 0
    · subst hjn
      by_cases hk : k' = -((s : ℤ) / ((r : ℤ) - 1))
      · have hklt : k' < (s : ℤ) / ((r : ℤ) - 1) := by
          rw [hk]; omega
        have hmem := (HodgeAtoms.BlowupCoefficientRings.mem_laurentOrderFiltration_iff
          Lr ((s : ℤ) / ((r : ℤ) - 1)) (ρ0 + ((r : ℂ) - 1) • lam)).mp hinit_j 0 k' hklt
        exact hmem
      · rw [map_add, map_smul, smul_eq_mul]
        have hρ0 : Lr.presentation.coefficient 0 k' ρ0 = 0 := by
          apply blowupLaurent_coefficient_eq_zero ℂ (r : ℤ) hρ_grad
          intro h2
          have hkk : k' = -((s : ℤ) / ((r : ℤ) - 1)) := by
            apply mul_right_cancel₀ hdeg_ne
            exact h2.symm.trans hkdeg.symm
          exact hk hkk
        have hlam0 : Lr.presentation.coefficient 0 k' lam = 0 := by
          rw [hlamcoeff k']
          simp [hk]
        rw [hρ0, hlam0]
        ring
    · have hjn_pos : 0 < jn := Nat.pos_of_ne_zero hjn
      rw [map_add, map_smul, smul_eq_mul]
      have hρ0 : Lr.presentation.coefficient jn k' ρ0 = 0 := by
        exact (HodgeAtoms.BlowupCoefficientRings.mem_blowupLaurentZFree_iff ℂ (r : ℤ) ρ0).mp
          hρ_zfree jn hjn_pos k'
      have hlam0 : Lr.presentation.coefficient jn k' lam = 0 := by
        rw [hlam_high_coeff jn k']
        let q : LaurentPolynomial (Polynomial ℂ) :=
          algebraMap ℂ (LaurentPolynomial (Polynomial ℂ)) (lambdaPhase r j) *
            LaurentPolynomial.T (-((s : ℤ) / ((r : ℤ) - 1)))
        have hqcoeff : ((q.coeff k').coeff jn) = 0 := by
          by_cases hk : k' = -((s : ℤ) / ((r : ℤ) - 1))
          · subst k'
            simp [q, LaurentPolynomial.coeff_C_mul, Polynomial.coeff_C, hjn]
          · simp [q, LaurentPolynomial.coeff_C_mul, Polynomial.coeff_C, Ne.symm hk]
        exact hqcoeff
      rw [hρ0, hlam0]
      ring
  have hρ_eq : ρ0 = -((r : Lr.1) - 1) * lam := by
    have hsmul_eq : ((r : ℂ) - 1) • lam = ((r : Lr.1) - 1) * lam := by
      rw [Algebra.smul_def]
      congr 1
      simp [map_sub, map_natCast]
    rw [neg_mul, ← hsmul_eq]
    exact eq_neg_of_add_eq_zero_left hdiff_zero
  exact ⟨hlamcoeff, hρ_eq⟩

end HodgeAtoms
