module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.root_input_shift

public section

namespace HodgeAtoms

/-- The even part `T(1)` of the one-root stationary Gaussian series on the constant input `1`
satisfies `z S d/dS T(1) = 0`: for every `n`, `z n` times its coefficient at `n` vanishes. -/
@[blueprint "stationary_gaussian_series_unit.higher_terms"]
theorem stationaryGaussianSeries_unit_higherTerms {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (n : ℤ) :
    ((z : R) * (n : R)) * (LaurentSeries.contract 2 (weightedStationaryGaussianSeries
      (fun _ : Unit => w) (fun _ => ρ) (by simp) z (1 : LaurentSeries R)) 0).coeff n = 0 := by
  have hshift := stationaryGaussianSeries_unit_rootInputShift w ρ z n
  have hrec := stationaryGaussianSeries_root_mul w ρ z (1 : LaurentSeries R) n
  rw [mul_one, hshift] at hrec
  linear_combination hrec

end HodgeAtoms
