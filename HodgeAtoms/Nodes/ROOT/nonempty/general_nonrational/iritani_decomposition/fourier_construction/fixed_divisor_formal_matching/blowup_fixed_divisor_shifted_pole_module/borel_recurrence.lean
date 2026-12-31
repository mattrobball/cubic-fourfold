module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.divisor_derivative.borel_loop_C_mul

public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.partial_fraction_algebra
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
import Mathlib.Algebra.Polynomial.Monic

public section

namespace HodgeAtoms

variable (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    {v : LocalizedBorelLoopCohomology Y ℂ} {a : ℤ → BorelCohomologyRing Y ℂ}

/-- Polynomial multiplication on the left acts by finite convolution at infinity. -/
theorem borelLoopExpansionAtInfinity_polynomial_mul
    (P : BorelLoopCohomologyRing Y ℂ) (h : BorelLoopExpansionAtInfinity Y ℂ v a) :
    BorelLoopExpansionAtInfinity Y ℂ (borelLoopToRational Y P * v)
      (fun i => P.sum fun j c => c * a (i - j)) := by
  have he : borelLoopToRational Y P * v =
      ∑ j ∈ P.support, borelLoopToRational Y
        (Polynomial.C (P.coeff j) * Polynomial.X ^ j) * v := by
    rw [← Finset.sum_mul, ← map_sum]
    exact congrArg (fun p => borelLoopToRational Y p * v) (Polynomial.sum_C_mul_X_pow_eq P).symm
  rw [he]
  refine borelLoopExpansionAtInfinity_sum Y ℂ P.support _
    (fun j i => P.coeff j * a (i - j)) ?_
  intro j _
  rw [borelLoopToRational_C_mul_X_pow, mul_assoc]
  exact borelLoopExpansionAtInfinity_z_pow_mul Y ℂ j
    (borelLoopExpansionAtInfinity_C_mul Y (P.coeff j) h)

/-- A loop with no negative coefficients in its expansion is polynomial. -/
theorem borelLoopExpansionAtInfinity_polynomial_of_nonnegative
    (h : BorelLoopExpansionAtInfinity Y ℂ v a) (hz : ∀ i : ℤ, i < 0 → a i = 0) :
    ∃ p : BorelLoopCohomologyRing Y ℂ, v = borelLoopToRational Y p := by
  obtain ⟨N, hN⟩ := ((borelLoopExpansionAtInfinity_iff Y ℂ v a).mp h).1
  let p : BorelLoopCohomologyRing Y ℂ :=
    ∑ n ∈ Finset.range (N.toNat + 1), Polynomial.monomial n (a n)
  have hp : (fun i : ℤ => if 0 ≤ i then p.coeff i.toNat else 0) = a := by
    funext i
    by_cases hi : 0 ≤ i
    · rw [ite_eq_left hi]
      simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply, Finset.sum_ite_eq', Finset.mem_range]
      split
      · rw [Int.toNat_of_nonneg hi]
      · exact (hN i (by omega)).symm
    · rw [ite_eq_right hi, hz i (by omega)]
  refine ⟨p, ?_⟩
  rw [borelLoopToRational_apply]
  have hh := borelPolynomialExpansionAtInfinity Y ℂ p
  rw [hp] at hh
  exact borelLoopExpansionAtInfinity_eq_of_same Y ℂ h hh


/-- On a fixed component, cancel the normal class before clearing the loop
denominator. This avoids introducing an extra pole at zero shift. -/
theorem borelLoopToRational_mul_of_normal_recurrence
    (htriv : ∀ (t : ℂˣ) (y : Y), t • y = y) (D : OrdinaryCohomologyRing Y ℂ)
    (P : BorelLoopCohomologyRing Y ℂ) (h : BorelLoopExpansionAtInfinity Y ℂ v a)
    (hr : ∀ i : ℤ, i < 0 → P.sum (fun j c =>
      (borelLambda Y ℂ - ordinaryToBorelCohomology Y htriv D) * c * a (i - j)) = 0) :
    ∃ p : BorelLoopCohomologyRing Y ℂ, borelLoopToRational Y P * v = borelLoopToRational Y p := by
  apply borelLoopExpansionAtInfinity_polynomial_of_nonnegative Y
    (borelLoopExpansionAtInfinity_polynomial_mul Y P h)
  intro i hi
  refine conv_cancel_regular _ ?_ P a i (hr i hi)
  obtain ⟨e, hc, hx⟩ := borelTrivialActionPolynomial Y htriv
  intro x hzero
  apply e.symm.injective
  rw [map_zero]
  apply (Polynomial.monic_X_sub_C D).mul_right_eq_zero_iff.mp
  rw [← hx, ← hc D, ← map_sub] at hzero
  have he := congrArg e.symm hzero
  rw [map_mul, e.symm_apply_apply, map_zero] at he
  exact he

end HodgeAtoms
