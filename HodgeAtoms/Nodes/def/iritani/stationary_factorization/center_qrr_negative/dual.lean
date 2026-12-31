module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_degree.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.laurent
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR

namespace QRR

/-- With first Chern degree concentrated at weight minus one, the
normalization weight is the signed shift of that degree. -/
theorem eulerNormalizationWeight_neg_one (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (d : effectiveNumericalCurveClasses F.over.hom) (a : W) (ha : (a : ℤ) = -1)
    (h : ∀ b, b ≠ a → bundleFirstChernDegree F (V b) d = 0) :
    let ρ := bundleFirstChernDegree F (V a) d
    eulerNormalizationWeight F hW V (Multiplicative.ofAdd d) =
      LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ) := by
  rw [eulerNormalizationWeight_apply, Finset.prod_eq_single_of_mem a (Finset.mem_univ _)]
  · simp [equivariantEulerFactor_def, ha, Int.cast_neg, Int.cast_one]
  · intro b _ hb
    simp [equivariantEulerFactor_def, h b hb]

/-- Once the inverse rank factor has removed the leading Laurent monomial,
the Euler-weighted dual gives the polynomial output matrix of the J-stage. -/
theorem normalized_euler_dual_coord (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    (e : LaurentPolynomial (CohomologyRing F)) (R : ℂ[T;T⁻¹])
    (x : CohomologyRing F) (A : CohomologyRing F →ₗ[ℂ] ℂ) :
    let tc := twistCohomologyClass F hW V (-1)
    e * AddMonoidAlgebra.map (algebraMap ℂ (CohomologyRing F)).toAddMonoidHom R =
      ∑ j ∈ Finset.range (tc.natDegree+1), AddMonoidAlgebra.single (-(j : ℤ)) (tc.coeff j) →
    AddMonoidAlgebra.map A.toAddMonoidHom (LaurentPolynomial.C x * e) * R =
      polyInvLambdaToLaurent (∑ j ∈ Finset.range (tc.natDegree+1),
        Polynomial.monomial j (A (tc.coeff j * x))) := by
  intro tc he
  rw [← laurent_map_mul_scalar, mul_assoc, he, Finset.mul_sum, AddMonoidAlgebra.map_sum,
    polyInvLambdaToLaurent_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hx : Commute x (tc.coeff j) := by
    have hmem : tc.coeff j ∈ DirectSum.summand ℂ (cohomologyPart F) (2*j) :=
      twistCohomologyClass_neg_coeff_mem F hW V j
    rw [DirectSum.summand_def] at hmem
    obtain ⟨v,hv⟩ := hmem
    rw [← hv]
    exact ordinaryCohomologyRing_commute_of_even (ComplexPoint F.over) (even_two_mul j) v x
  rw [← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.single_mul_single, zero_add, hx.eq,
    AddMonoidAlgebra.map_single, LaurentPolynomial.single_eq_C_mul_T, Polynomial.aeval_monomial,
    LaurentPolynomial.T_pow, mul_neg_one, LaurentPolynomial.C_eq_algebraMap]
  rfl

end QRR
end HodgeAtoms
