module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.formula_linear

public section

namespace HodgeAtoms

/-- The even part of the one-root stationary Gaussian series is additive in the input. -/
@[blueprint "stationary_gaussian_series_linear.add"]
theorem stationaryGaussianSeries_linear_add {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (f g : LaurentSeries R) :
    LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (f + g)) 0 =
      LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (f)) 0 +
      LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (g)) 0 := by
  have hrep : ∀ (h : LaurentSeries R) (N : ℤ), N ≤ h.order →
      h = HahnSeries.single N 1 * HahnSeries.ofPowerSeries ℤ R
        (PowerSeries.X ^ (h.order - N).toNat * h.powerSeriesPart) := by
    intro h N hN
    rw [map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc, HahnSeries.single_mul_single,
      one_mul, Int.toNat_of_nonneg (sub_nonneg.2 hN), add_sub_cancel,
      LaurentSeries.single_order_mul_powerSeriesPart]
  obtain ⟨Pf, hf⟩ : ∃ P : PowerSeries R,
      f = HahnSeries.single (min f.order g.order) 1 * HahnSeries.ofPowerSeries ℤ R P :=
    ⟨_, hrep f _ (min_le_left _ _)⟩
  obtain ⟨Pg, hg⟩ : ∃ P : PowerSeries R,
      g = HahnSeries.single (min f.order g.order) 1 * HahnSeries.ofPowerSeries ℤ R P :=
    ⟨_, hrep g _ (min_le_right _ _)⟩
  have hfg : f + g = HahnSeries.single (min f.order g.order) 1 *
      HahnSeries.ofPowerSeries ℤ R (Pf + Pg) := by
    rw [map_add, mul_add, ← hf, ← hg]
  rw [weightedStationaryGaussianSeries_normalizationIndependence _ _ (by simp) z (f + g) _ _ hfg,
    weightedStationaryGaussianSeries_normalizationIndependence _ _ (by simp) z f _ _ hf,
    weightedStationaryGaussianSeries_normalizationIndependence _ _ (by simp) z g _ _ hg,
    (weightedStationaryGaussianSeries_formulaLinear _ _ (by simp) z _ 0 Pf Pg).1,
    LaurentSeries.contract_add]

end HodgeAtoms
