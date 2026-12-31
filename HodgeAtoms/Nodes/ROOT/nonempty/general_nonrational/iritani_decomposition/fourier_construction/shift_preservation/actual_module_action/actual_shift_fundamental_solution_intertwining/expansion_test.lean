module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.«def».iritani.borel_loop_map
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pairing_expansion
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
public noncomputable section
open scoped TensorProduct
namespace HodgeAtoms

local notation "M" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
local notation "P" => Polynomial ℂ
local notation "L₀" => LocalizedBorelLoopCohomology PUnit ℂ
variable {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Evaluating the parameter polynomial before or after localization gives the same loop. -/
theorem borelLoopToRational_parameter (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (p : P) :
    algebraMap A (LocalizedBorelLoopCohomology Y ℂ)
      (algebraMap M A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true) p)) =
    borelLoopToRational Y (Polynomial.C (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p)) := by
  let q : M := Polynomial.aeval (R := ℂ) (MvPolynomial.X true) p
  have eq : algebraMap M (BorelLoopCohomologyRing Y ℂ) q =
      Polynomial.C (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) p) := by
    unfold q
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial]
      simp only [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      rw [borelLoopAlgebra_algebraMap_X_true]
      exact congrArg (· * Polynomial.C (borelLambda Y ℂ) ^ n)
        (borelLoopAlgebra_algebraMap_C Y c)
  rw [← eq, borelLoopToRational_apply]
  change algebraMap M A q ⊗ₜ[M] (1 : BorelLoopCohomologyRing Y ℂ) = _
  have h (Z : Type) [Semiring Z] [Algebra M Z] : algebraMap M Z q = q • (1 : Z) := by
    rw [Algebra.smul_def, mul_one]
  rw [h A, h (BorelLoopCohomologyRing Y ℂ), TensorProduct.smul_tmul]

/-- An A-linear functional agreeing on constants with a polynomial-valued test reads
every Laurent coefficient by that test evaluated at the parameter of a point. -/
theorem borelLoopExpansionAtInfinity_linear_test
    (T : LocalizedBorelLoopCohomology Y ℂ →ₗ[A] A)
    (l : BorelCohomologyRing Y ℂ →ₗ[ℂ] P)
    (hl : ∀ (c : P) x, l (Polynomial.aeval (R := ℂ) (borelLambda Y ℂ) c * x) = c * l x)
    (hT : ∀ x, T (borelLoopToRational Y (Polynomial.C x)) =
      algebraMap M A (Polynomial.aeval (R := ℂ) (MvPolynomial.X true) (l x)))
    {u : LocalizedBorelLoopCohomology Y ℂ} {a : ℤ → BorelCohomologyRing Y ℂ}
    (hu : BorelLoopExpansionAtInfinity Y ℂ u a) :
    BorelLoopExpansionAtInfinity PUnit ℂ (algebraMap A L₀ (T u))
      (fun i => Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) (l (a i))) := by
  let L := (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)).toLinearMap.comp l
  refine borelLoopExpansionAtInfinity_test L (fun c x => ?_)
    (fun v => algebraMap A L₀ (T v)) (fun s p => ?_) hu
  · simp only [L, LinearMap.comp_apply, AlgHom.toLinearMap_apply, hl, map_mul]
  have tensor (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
      (w : A) (r : BorelLoopCohomologyRing Z ℂ) :
      w ⊗ₜ[M] r = w • borelLoopToRational Z r := by
    rw [borelLoopToRational_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have scalar (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
      (w : A) (r : BorelLoopCohomologyRing Z ℂ) :
      w • borelLoopToRational Z r =
        algebraMap A (LocalizedBorelLoopCohomology Z ℂ) w * borelLoopToRational Z r := by
    rw [← tensor, borelLoopToRational_apply]
    change w ⊗ₜ[M] r = (w ⊗ₜ[M] (1 : BorelLoopCohomologyRing Z ℂ)) * _
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  rw [tensor, tensor, map_smul, smul_eq_mul, map_mul, scalar]
  congr 1
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : borelLoopMap L (p+q) = borelLoopMap L p + borelLoopMap L q := by
      ext n
      simp only [borelLoopMap_coeff, Polynomial.coeff_add, map_add]
    rw [h, map_add, map_add, map_add, map_add, hp, hq]
  | monomial n x =>
    have h : borelLoopMap L (Polynomial.monomial n x) = Polynomial.monomial n (L x) := by
      ext j
      rw [borelLoopMap_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
      by_cases hj : n = j <;> simp [hj]
    have shift (Z : Type) [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
        (z : BorelCohomologyRing Z ℂ) :
        borelLoopToRational Z (Polynomial.monomial n z) =
          (algebraMap M A (MvPolynomial.X false)) ^ n • borelLoopToRational Z (Polynomial.C z) := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, borelLoopToRational_C_mul_X_pow,
        scalar, map_pow]
      rfl
    rw [h, shift, shift, map_smul, smul_eq_mul, map_mul, hT, borelLoopToRational_parameter,
      scalar]
    rfl

end HodgeAtoms
