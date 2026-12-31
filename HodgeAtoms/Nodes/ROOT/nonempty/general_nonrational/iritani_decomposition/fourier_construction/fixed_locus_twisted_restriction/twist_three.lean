module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cohomology_parity
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.geometric_flow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.correlator_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».qrr_flow.api
import HodgeAtoms.Nodes.«def».qrr_flow.flow_three
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR LaurentPolynomial

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme)
set_option quotPrecheck false
local notation "D" => TopologicalSpace.dim F.over.left
local notation "Rk" => (∏ α : W, equivariantEulerFactor α (-(bundleRank F (V α) : ℤ)))

theorem bigJFixed_twist_positive (i : ℕ) :
    (twistCohomologyClass F hW V 1).coeff i =
    ∑ r ∈ Finset.range (D + 1), (r.factorial : ℂ)⁻¹ • ((twistExponent F V) ^ r).coeff i := by
  rw [twistCohomologyClass_eq_sum F V hW, Polynomial.finsetSum_coeff]
  simp only [one_smul, AddMonoidAlgebra.coeff_smul_apply]

/-- The stable three-point degree-zero twisted vertex is a finite Laurent sum
of ordinary traces, in the original order of the inputs. -/
theorem bigJFixed_twist_three (a : Fin 3 → CohomologyRing F) :
    eulerNormalizationTwistedCorrelator F hW V 3 0 a 0 =
    ∑ j ∈ Finset.range (D + 1), (Rk * T (-(j : ℤ))) *
      C (cohomologyForm F (a 0 * a 1 * a 2 * (twistCohomologyClass F hW V 1).coeff j)) := by
  have he := qrrFlowTwistedCorrelator_snd_evalOne F W hW V 3 0 0 a
  have h := qrrFlowTwistedCorrelator_snd_three F hW V 0 a
  rw [h, ite_eq_left rfl] at he
  rw [eulerNormalizationTwistedCorrelator_scaling, show Multiplicative.ofAdd (0 :
    Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
      F.over.hom) = 1 from rfl, map_one, mul_one]
  unfold twistedCorrelators
  rw [← he, polyInvLambdaToLaurent_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bigJFixed_twist_positive, cohomologyForm_mul, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_smul, smul_eq_mul, ← Polynomial.C_mul_X_pow_eq_monomial,
    map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, T_pow]
  simp only [mul_neg, mul_one, show algebraMap ℂ (LaurentPolynomial ℂ) = C from rfl]
  ac_rfl

theorem bigJFixed_inverse_trace :
    ∃ inv : LaurentPolynomial (CohomologyRing F),
      inv * gradedBundleEquivariantEulerClass F W V = 1 ∧
      ∀ (a : Fin 3 → CohomologyRing F) (l : ℤ),
        (eulerNormalizationTwistedCorrelator F hW V 3 0 a 0).coeff l =
          cohomologyForm F (a 0 * a 1 * a 2 * inv.coeff l) := by
  obtain ⟨Φ,hΦ,inv,hi,hc⟩ := bigJFixed_euler_inverse F hW V
  have hd : (twistCohomologyClass F hW V 1).natDegree ≤ D := by
    apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [bigJFixed_twist_positive]
    exact Finset.sum_eq_zero fun r _ => by
      rw [twistExponent_pow_coeff_eq_zero F V r i hi, smul_zero]
  refine ⟨inv,hi,fun a l => ?_⟩
  rw [bigJFixed_twist_three, hc, hΦ _ hd, Finset.smul_sum, map_sum,
    Finsupp.finsetSum_apply, Finset.mul_sum, map_sum]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [TensorProduct.smul_tmul', smul_eq_mul, TauCeti.laurentTensorCoeff_tmul_apply,
    mul_smul_comm, map_smul, smul_eq_mul, mul_comm _ (C _), coeff_C_mul, mul_comm]

end HodgeAtoms
