module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.rho_independence_criterion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_unit.moment_eval_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_series_linear.normalization_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.all_roots
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.integrand_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.integrand_eval
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- Translation invariance of the weighted stationary Gaussian series at
input `1`: moving every root `eps_i` by `w_i s` does not change the series,
for any `s`. -/
@[blueprint "weighted_stationary_gaussian_translation_independence"]
theorem weightedStationaryGaussianSeries_translation {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (w : ι → ℚˣ) (ε : ι → R)
    (hc : (∑ i, ((w i : ℚ))) ≠ 0) (z : Rˣ) (s : R) :
    weightedStationaryGaussianSeries w
        (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * s) hc z 1 =
      weightedStationaryGaussianSeries w ε hc z 1 := by
  classical
  set cQ : ℚ := ∑ i, ((w i : ℚ)) with hcQdef
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set ρsS : Polynomial R := ∑ i, (Polynomial.C (ε i) +
    Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X) with hρsdef
  set NFS : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor w
      (fun i => Polynomial.C (ε i) +
        Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X) zS with hNFSdef
  set JS : PowerSeries (Polynomial (Polynomial R)) :=
    weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ)) ρsS zS NFS 0 1 with hJSdef
  set cC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) cQ)) with hcCdef
  set Eu : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R)))
    with hEudef
  set Qser : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.X * (cC * Eu * JS) with hQserdef
  have hρ : Polynomial.derivative ρsS = Polynomial.C (algebraMap ℚ R cQ) := by
    rw [hρsdef, Polynomial.derivative_sum]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_mul, mul_zero, zero_add, add_zero, mul_one]
    rw [← map_sum, ← map_sum, ← hcQdef]
  have hzInvEq : (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) =
      Polynomial.C (((z⁻¹ : Rˣ) : R)) := by simp [hzSdef]
  have hNFcond : coeffwiseUDerivative NFS +
        PowerSeries.X ^ 2 * PowerSeries.derivative NFS =
      -PowerSeries.X * (PowerSeries.C (ρsS * Polynomial.C (((z⁻¹ : Rˣ) : R))) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) ((Fintype.card ι : ℚ) / 2))) * NFS := by
    have h := stationaryGaussianTranslation_allRoots w ε z
    rw [hzInvEq] at h
    exact h
  have hcoeff := stationaryGaussianTranslation_integrandCoefficient
    cQ ((Fintype.card ι : ℚ)) ρsS z NFS hρ hNFcond
  have hPmap : ∀ (τ : R) (k : ℕ),
      (PowerSeries.coeff k JS).map (Polynomial.evalRingHom τ) =
        PowerSeries.coeff k
          (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
            (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
            (weightedStationaryNormalFactor w
              (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1) := by
    intro τ k
    exact stationaryGaussianTranslation_integrandEval w ε z τ k
  have keyeq : ∀ k : ℕ,
      (∑ n ∈ Finset.range
          ((PowerSeries.coeff k
            (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
              (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * s)) z
              (weightedStationaryNormalFactor w
                (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * s) z) 0 1)).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments
            (((PowerSeries.coeff k
              (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
                (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * s)) z
                (weightedStationaryNormalFactor w
                  (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * s) z) 0 1)) :
              Polynomial R) : PowerSeries R)) * (z : R) ^ n) =
      (∑ n ∈ Finset.range
          ((PowerSeries.coeff k
            (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
              (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * 0)) z
              (weightedStationaryNormalFactor w
                (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * 0) z) 0 1)).natDegree / 2 + 1),
        PowerSeries.coeff n
          (formalGaussianStationaryMoments
            (((PowerSeries.coeff k
              (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
                (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * 0)) z
                (weightedStationaryNormalFactor w
                  (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * 0) z) 0 1)) :
              Polynomial R) : PowerSeries R)) * (z : R) ^ n) := by
    intro k
    obtain ⟨a, ha⟩ := gaussianMoment_rhoIndependenceCriterion z
      (PowerSeries.coeff k JS) (PowerSeries.coeff k Qser) (fun i => hcoeff k i)
    have key : ∀ τ : R, a =
        ∑ n ∈ Finset.range
          ((PowerSeries.coeff k
            (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
              (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
              (weightedStationaryNormalFactor w
                (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1)).natDegree / 2 + 1),
          PowerSeries.coeff n
            (formalGaussianStationaryMoments
              (((PowerSeries.coeff k
                (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
                  (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
                  (weightedStationaryNormalFactor w
                    (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1)) :
                Polynomial R) : PowerSeries R)) * (z : R) ^ n := by
      intro τ
      have h2 := gaussianMoment_eval_map τ (z : R) (PowerSeries.coeff k JS)
      rw [hPmap τ k] at h2
      have h3 : Polynomial.evalRingHom τ (Polynomial.C a) =
          ∑ n ∈ Finset.range
            ((PowerSeries.coeff k
              (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
                (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
                (weightedStationaryNormalFactor w
                  (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1)).natDegree / 2 + 1),
            PowerSeries.coeff n
              (formalGaussianStationaryMoments
                (((PowerSeries.coeff k
                  (weightedStationaryIntegrand cQ ((Fintype.card ι : ℚ))
                    (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
                    (weightedStationaryNormalFactor w
                      (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1)) :
                  Polynomial R) : PowerSeries R)) * (z : R) ^ n := by
        rw [ha]
        exact h2
      simpa using h3
    exact (key s).symm.trans (key 0)
  have hForm : ∀ roots : ι → R,
      weightedStationaryGaussianSeries w roots hc z 1 =
        HahnSeries.single (2 * (0 : ℤ))
          (algebraMap ℚ R ((∑ i, ((w i : ℚ))) ^ (0 : ℤ))) *
          HahnSeries.ofPowerSeries ℤ R
            (PowerSeries.mk fun k =>
              ∑ n ∈ Finset.range
                ((PowerSeries.coeff k
                  (weightedStationaryIntegrand (∑ i, ((w i : ℚ)))
                    ((Fintype.card ι : ℚ))
                    (∑ i, roots i) z
                    (weightedStationaryNormalFactor w roots z) 0 1)).natDegree / 2 + 1),
                PowerSeries.coeff n
                  (formalGaussianStationaryMoments
                    ((PowerSeries.coeff k
                      (weightedStationaryIntegrand (∑ i, ((w i : ℚ)))
                        ((Fintype.card ι : ℚ))
                        (∑ i, roots i) z
                        (weightedStationaryNormalFactor w roots z) 0 1)).toPowerSeries)) *
                  (z : R) ^ n) := by
    intro roots
    rw [weightedStationaryGaussianSeries_normalizationIndependence w roots hc z 1 0 1
      (by simp)]
    dsimp only
    rw [weightedStationaryIntegrand_eq, weightedStationaryNormalFactor_eq, mul_one]
  rw [hForm (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * s), hForm ε]
  congr 1
  congr 1
  refine PowerSeries.ext fun k => ?_
  simp only [PowerSeries.coeff_mk]
  have hkeq := keyeq k
  simp only [mul_zero, add_zero] at hkeq
  exact hkeq

end HodgeAtoms
