module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.smul

@[expose] public section

namespace HodgeAtoms

/-- The even part of the one-root stationary Gaussian series is linear over the
coefficient ring, although its definition normalizes by the order of the input. -/
@[blueprint "stationary_gaussian_series_linear"]
theorem stationaryGaussianSeries_linear {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (b : R) (f g : LaurentSeries R) :
    LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z (HahnSeries.C b * f + g)) 0 =
      HahnSeries.C b * LaurentSeries.contract 2 (weightedStationaryGaussianSeries
        (fun _ : Unit => w) (fun _ => ρ) (by simp) z f) 0 +
      LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z g) 0 := by
  rw [stationaryGaussianSeries_linear_add, stationaryGaussianSeries_linear_smul]

end HodgeAtoms
