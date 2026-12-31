module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.higher_terms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.constant_term

@[expose] public section

namespace HodgeAtoms

/-- The Bernoulli normalization of the one-root stationary Gaussian series: the
even part of its value on the constant input `1` is exactly `1`. -/
@[blueprint "stationary_gaussian_series_unit"]
theorem stationaryGaussianSeries_unit {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) :
    LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (1 : LaurentSeries R)) 0 = 1 := by
  ext n
  rw [HahnSeries.coeff_one]
  have h1 := stationaryGaussianSeries_unit_higherTerms w ρ z n
  split_ifs with hn
  · subst hn
    exact stationaryGaussianSeries_unit_constantTerm w ρ z
  · have hnR : IsUnit (n : R) := by
      rw [← map_intCast (algebraMap ℚ R)]
      exact (isUnit_iff_ne_zero.2 (Int.cast_ne_zero.2 hn)).map (algebraMap ℚ R)
    exact ((z.isUnit.mul hnR).mul_right_eq_zero).1 h1

end HodgeAtoms
