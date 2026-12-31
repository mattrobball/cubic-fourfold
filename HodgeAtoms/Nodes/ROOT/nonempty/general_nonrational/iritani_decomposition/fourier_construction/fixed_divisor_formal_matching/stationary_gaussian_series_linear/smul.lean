module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.formula_linear

public section

namespace HodgeAtoms

/-- The even part of the one-root stationary Gaussian series commutes with multiplication of the input by a constant. -/
@[blueprint "stationary_gaussian_series_linear.smul"]
theorem stationaryGaussianSeries_linear_smul {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (b : R) (f : LaurentSeries R) :
    LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (HahnSeries.C b * f)) 0 =
      HahnSeries.C b * LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (f)) 0 := by
  have hf : f = HahnSeries.single f.order 1 * HahnSeries.ofPowerSeries ℤ R f.powerSeriesPart :=
    (LaurentSeries.single_order_mul_powerSeriesPart f).symm
  have hbf : HahnSeries.C b * f = HahnSeries.single f.order 1 *
      HahnSeries.ofPowerSeries ℤ R (PowerSeries.C b * f.powerSeriesPart) := by
    rw [map_mul, HahnSeries.ofPowerSeries_C, mul_left_comm, ← hf]
  rw [weightedStationaryGaussianSeries_normalizationIndependence _ _ (by simp) z (HahnSeries.C b * f) _ _
      hbf,
    weightedStationaryGaussianSeries_normalizationIndependence _ _ (by simp) z f _ _ hf,
    (weightedStationaryGaussianSeries_formulaLinear _ _ (by simp) z _ b f.powerSeriesPart 0).2,
    HahnSeries.C_mul_eq_smul, HahnSeries.C_mul_eq_smul, LaurentSeries.contract_smul]

end HodgeAtoms
