module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.rho_independence_criterion
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.moment_eval_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.integrand_eval_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.integrand_r_derivative_identity

public section

namespace HodgeAtoms

/-- The truncated Gaussian moment sum of each `t`-coefficient of the exponent-zero,
factor-one one-root integrand is independent of the root parameter. -/
@[blueprint "stationary_gaussian_series_unit.moment_root_independence"]
theorem weightedStationaryIntegrand_momentRootIndependence {R : Type*} [CommRing R]
    [Algebra ℚ R] (w : ℚˣ) (ρ σ : R) (z : Rˣ) (k : ℕ) :
    let Pρ : Polynomial R := PowerSeries.coeff k
      (weightedStationaryIntegrand (w : ℚ) 1 ρ z
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρ) z) 0 1)
    let Pσ : Polynomial R := PowerSeries.coeff k
      (weightedStationaryIntegrand (w : ℚ) 1 σ z
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => σ) z) 0 1)
    ∑ n ∈ Finset.range (Pρ.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments ((Pρ : Polynomial R) : PowerSeries R)) *
          (z : R) ^ n =
      ∑ n ∈ Finset.range (Pσ.natDegree / 2 + 1),
        PowerSeries.coeff n (formalGaussianStationaryMoments ((Pσ : Polynomial R) : PowerSeries R)) *
          (z : R) ^ n := by
  obtain ⟨a, ha⟩ := gaussianMoment_rhoIndependenceCriterion z (PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1)) (PowerSeries.coeff k
      (PowerSeries.X *
        (PowerSeries.rescale (-Polynomial.X)
            (PowerSeries.exp (Polynomial (Polynomial R))) * (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1))))
    (fun i => weightedStationaryIntegrand_rDerivative_identity w z k i)
  have key : ∀ τ : R, a =
      ∑ n ∈ Finset.range ((PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 τ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => τ) z) 0 1)).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments (((PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 τ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => τ) z) 0 1)) : Polynomial R) : PowerSeries R)) *
          (z : R) ^ n := by
    intro τ
    have h2 := gaussianMoment_eval_map τ (z : R) (PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 Polynomial.X
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1))
    rw [weightedStationaryIntegrand_eval_map w τ z k] at h2
    have h3 : Polynomial.evalRingHom τ (Polynomial.C a) =
        ∑ n ∈ Finset.range ((PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 τ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => τ) z) 0 1)).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments (((PowerSeries.coeff k (weightedStationaryIntegrand (w : ℚ) 1 τ z
          (weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => τ) z) 0 1)) : Polynomial R) : PowerSeries R)) *
          (z : R) ^ n := by
      rw [ha]
      exact h2
    simpa using h3
  dsimp only
  exact (key ρ).symm.trans (key σ)

end HodgeAtoms
