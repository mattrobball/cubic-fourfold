module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.smul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_root_mul.inverse_variable_mul

@[expose] public section

namespace HodgeAtoms

/-- Integration by parts for the one-root stationary Gaussian series: multiplying
the input by the root `h = wλ + ρ` acts on the even part as `S + z S ∂_S`, where
the Laurent variable is `S⁻¹`. -/
@[blueprint "stationary_gaussian_series_root_mul"]
theorem stationaryGaussianSeries_root_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) (f : LaurentSeries R) (n : ℤ) :
    (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z
        ((HahnSeries.C (algebraMap ℚ R (w : ℚ)) * HahnSeries.single (-1) 1 +
          HahnSeries.C ρ) * f)) 0).coeff n =
      (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
        (fun _ => ρ) (by simp) z f) 0).coeff (n + 1) -
      (z : R) * (n : R) * (LaurentSeries.contract 2 (weightedStationaryGaussianSeries
        (fun _ : Unit => w) (fun _ => ρ) (by simp) z f) 0).coeff n := by
  have hsplit : (HahnSeries.C (algebraMap ℚ R (w : ℚ)) * HahnSeries.single (-1) 1 +
      HahnSeries.C ρ) * f =
      HahnSeries.C (algebraMap ℚ R (w : ℚ)) * (HahnSeries.single (-1) 1 * f) +
        HahnSeries.C ρ * f := by
    rw [add_mul, mul_assoc]
  rw [hsplit, stationaryGaussianSeries_linear, stationaryGaussianSeries_linear_smul]
  have key := stationaryGaussianSeries_rootMul_inverseVariableMul w ρ z f n
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_add, HahnSeries.coeff_smul,
    smul_eq_mul] at key ⊢
  rw [key]
  ring

end HodgeAtoms
