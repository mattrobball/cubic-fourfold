module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.normal_factor_shift

public section

namespace HodgeAtoms

/-- The integrand-level change of root: the integrand with exponent shift `-1` and
power-series factor `w + ρ u` at root `ρ` is `w` times the integrand with exponent
shift `0` and factor `1` at root `ρ - z`. -/
@[blueprint "stationary_gaussian_series_unit.integrand_root_shift"]
theorem weightedStationaryIntegrand_rootShift {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) :
    weightedStationaryIntegrand (w : ℚ) 1 ρ z
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) (-1)
        (PowerSeries.C (algebraMap ℚ R (w : ℚ)) + PowerSeries.C ρ * PowerSeries.X) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) *
        weightedStationaryIntegrand (w : ℚ) 1 (ρ - (z : R)) z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - (z : R)) z)
          0 1 := by
  rw [weightedStationaryIntegrand_eq, weightedStationaryIntegrand_eq]
  have hz1 : (z : R) * (↑(z⁻¹ : Rˣ) : R) = 1 := by
    exact_mod_cast Units.mul_inv z
  have harg : algebraMap ℚ R (1 - 1 / 2 - ((-1 : ℤ) : ℚ)) - ρ * ↑(z⁻¹ : Rˣ) =
      algebraMap ℚ R (1 - 1 / 2 - ((0 : ℤ) : ℚ)) - (ρ - (z : R)) * ↑(z⁻¹ : Rˣ) := by
    have hexpand : (ρ - (z : R)) * ↑(z⁻¹ : Rˣ) = ρ * ↑(z⁻¹ : Rˣ) - 1 := by
      rw [sub_mul, hz1]
    rw [hexpand]
    push_cast
    ring
  have hinv0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) = 0 := by
    rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow two_ne_zero,
      mul_zero, zero_mul]
  have hinv : PowerSeries.HasSubst
      (PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R))) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hinv0
  have hsubst :
      PowerSeries.subst
          (PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) * PowerSeries.X ^ 2 *
            PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R)))
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z *
            (PowerSeries.C (algebraMap ℚ R (w : ℚ)) + PowerSeries.C ρ * PowerSeries.X)) =
        PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) *
          PowerSeries.subst
            (PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) * PowerSeries.X ^ 2 *
              PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R)))
            (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ - (z : R)) z *
              1) := by
    have hCinv : PowerSeries.subst
          (PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) * PowerSeries.X ^ 2 *
            PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial R)))
          (PowerSeries.C (algebraMap ℚ R (w : ℚ))) =
        PowerSeries.C (Polynomial.C (algebraMap ℚ R (w : ℚ))) := by
      rw [← PowerSeries.coe_substAlgHom hinv,
        show PowerSeries.C (algebraMap ℚ R (w : ℚ)) =
          algebraMap R (PowerSeries R) (algebraMap ℚ R (w : ℚ)) by
          rw [PowerSeries.algebraMap_apply, Algebra.algebraMap_self_apply],
        AlgHom.commutes, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply,
        Algebra.algebraMap_self_apply]
    rw [weightedStationaryNormalFactor_rootShift w ρ z, mul_one,
      PowerSeries.subst_mul hinv, hCinv]
  rw [harg, hsubst]
  ring

end HodgeAtoms
