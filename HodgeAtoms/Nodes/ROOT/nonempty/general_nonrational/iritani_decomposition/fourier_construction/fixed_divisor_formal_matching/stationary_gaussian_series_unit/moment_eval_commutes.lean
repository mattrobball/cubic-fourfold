module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Evaluation at a root commutes with the truncated formal Gaussian moment sum: extending
both sums to a common limit (terms above the degree vanish, and the degree can drop under
evaluation) makes the equality coefficientwise. -/
@[blueprint "stationary_gaussian_series_unit.moment_eval_commutes"]
theorem gaussianMoment_eval_map {R : Type*} [CommRing R] (ρ : R) (zz : R)
    (P : Polynomial (Polynomial R)) :
    Polynomial.evalRingHom ρ
        (∑ n ∈ Finset.range (P.natDegree / 2 + 1),
          PowerSeries.coeff n
              (formalGaussianStationaryMoments
                ((P : Polynomial (Polynomial R)) : PowerSeries (Polynomial R))) *
            (Polynomial.C zz) ^ n) =
      ∑ n ∈ Finset.range ((P.map (Polynomial.evalRingHom ρ)).natDegree / 2 + 1),
        PowerSeries.coeff n
            (formalGaussianStationaryMoments
              (((P.map (Polynomial.evalRingHom ρ)) : Polynomial R) : PowerSeries R)) *
          zz ^ n := by
  set K := P.natDegree / 2 + (P.map (Polynomial.evalRingHom ρ)).natDegree / 2 + 1 with hKdef
  have hKP : P.natDegree / 2 + 1 ≤ K := by omega
  have hKQ : (P.map (Polynomial.evalRingHom ρ)).natDegree / 2 + 1 ≤ K := by omega
  rw [formalGaussianStationaryMoments_sum_eq (Polynomial.C zz) P K hKP,
    formalGaussianStationaryMoments_sum_eq zz (P.map (Polynomial.evalRingHom ρ)) K hKQ,
    map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp [Polynomial.coeff_map]

end HodgeAtoms
