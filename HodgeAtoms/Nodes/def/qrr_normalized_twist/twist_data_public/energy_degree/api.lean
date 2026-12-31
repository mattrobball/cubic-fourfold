module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
import all HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy_api2.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import Mathlib.RingTheory.Nilpotent.Exp
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_private.helpers_0

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct

namespace HodgeAtoms.QRR

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ}

/-- The coefficient of `λ⁻ʲ` in `c(V)⁻¹ = twistCohomologyClass F hW V (-1)` has cohomological
degree `2j`. -/
theorem twistCohomologyClass_neg_coeff_mem (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme) (j : ℕ) :
    (twistCohomologyClass F hW V (-1)).coeff j ∈
      DirectSum.summand ℂ (cohomologyPart F) (2 * j) := by
  classical
  have h0 : ((-1 : ℤ) • twistExponent F V) ^ (TopologicalSpace.dim F.over.left + 1) = 0 := by
    rw [smul_pow, twistExponent_pow_eq_zero, smul_zero]
  have hdef : twistCohomologyClass F hW V (-1) =
      letI : Module ℚ (Polynomial (CohomologyRing F)) := Module.compHom _ (algebraMap ℚ ℂ)
      IsNilpotent.exp ((-1 : ℤ) • twistExponent F V) := rfl
  rw [hdef, exp_eq_complex_sum (A := Polynomial (CohomologyRing F)) h0]
  rw [Polynomial.finsetSum_coeff]
  refine Submodule.sum_mem _ fun i _ => ?_
  -- coefficient of `(i!)⁻¹ • (-1 • twistExponent)^i`
  have hneg : ((-1 : ℤ) • twistExponent F V) = -twistExponent F V := by
    rw [neg_one_smul]
  rw [hneg]
  have hpow : (-twistExponent F V) ^ i = ((-1 : ℂ) ^ i) • (twistExponent F V) ^ i := by
    rw [← neg_one_smul ℂ (twistExponent F V), smul_pow]
  rw [hpow]
  have hsmul : ((i.factorial : ℂ)⁻¹) • (((-1 : ℂ) ^ i) • (twistExponent F V) ^ i) =
      (((i.factorial : ℂ)⁻¹) * ((-1 : ℂ) ^ i)) • (twistExponent F V) ^ i := by
    rw [smul_smul]
  rw [hsmul, Polynomial.coeff_smul]
  exact Submodule.smul_mem _ _ (twistExponent_pow_coeff_mem F V i j)

end HodgeAtoms.QRR
