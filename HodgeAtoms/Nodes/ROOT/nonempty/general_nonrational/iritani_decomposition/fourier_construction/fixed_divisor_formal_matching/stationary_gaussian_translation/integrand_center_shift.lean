module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

public section

namespace HodgeAtoms

/-- Integrand-level center shift for abstract normal factors: shifting the root
sum by `k • z` and lowering the normalization exponent by `k` leaves the
integrand unchanged when `NF' * Q = NF`, since the two changes to the linear
exponent cancel. -/
theorem weightedStationaryIntegrand_centerShift {R : Type*} [CommRing R] [Algebra ℚ R]
    (c d : ℚ) (ρ : R) (z : Rˣ) (NF' NF Q P : PowerSeries R) (k M : ℤ)
    (hNF : NF' * Q = NF) :
    weightedStationaryIntegrand c d (ρ + (k : R) * (z : R)) z NF' (M - k) (Q * P) =
      weightedStationaryIntegrand c d ρ z NF M P := by
  have hz1 : (z : R) * ((z⁻¹ : Rˣ) : R) = 1 := by
    exact_mod_cast Units.mul_inv z
  have e1 : (ρ + (k : R) * (z : R)) * ((z⁻¹ : Rˣ) : R) =
      ρ * ((z⁻¹ : Rˣ) : R) + (k : R) := by
    linear_combination (k : R) * hz1
  have e2 : algebraMap ℚ R (1 - d / 2 - ((M - k : ℤ) : ℚ)) =
      algebraMap ℚ R (1 - d / 2 - (M : ℚ)) + (k : R) := by
    rw [← map_intCast (algebraMap ℚ R) k, ← map_add]
    congr 1
    push_cast
    ring
  have hexp : algebraMap ℚ R (1 - d / 2 - ((M - k : ℤ) : ℚ)) -
        (ρ + (k : R) * (z : R)) * ((z⁻¹ : Rˣ) : R) =
      algebraMap ℚ R (1 - d / 2 - (M : ℚ)) - ρ * ((z⁻¹ : Rˣ) : R) := by
    rw [e1, e2]
    ring
  have hP : NF' * (Q * P) = NF * P := by
    rw [← mul_assoc, hNF]
  rw [weightedStationaryIntegrand_eq, weightedStationaryIntegrand_eq, hexp, hP]

end HodgeAtoms
