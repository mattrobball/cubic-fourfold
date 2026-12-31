module

public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.LocalizedBorelLoopCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import Mathlib.Algebra.Polynomial.Degree.Support

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A polynomial loop is the sum of its coefficients times powers of the loop parameter. -/
theorem one_tmul_eq_sum_smul_constant (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (p : BorelLoopCohomologyRing Y ℂ) :
    ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p :
      LocalizedBorelLoopCohomology Y ℂ) = ∑ i ∈ p.support,
        (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
          (MvPolynomial.X false ^ i)) •
        ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
          Polynomial.C (p.coeff i) : LocalizedBorelLoopCohomology Y ℂ) := by
  haveI : IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (LocalizedBorelLoopCohomology Y ℂ) :=
    inferInstanceAs (IsScalarTower (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ)
      (HomogeneousParameterLocalization ℂ ⊗[MvPolynomial Bool ℂ] BorelLoopCohomologyRing Y ℂ))
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [IsScalarTower.algebraMap_smul, ← TensorProduct.tmul_smul, Algebra.smul_def, map_pow,
    borelLoopAlgebra_algebraMap_X_false, Polynomial.X_pow_mul]

end HodgeAtoms
