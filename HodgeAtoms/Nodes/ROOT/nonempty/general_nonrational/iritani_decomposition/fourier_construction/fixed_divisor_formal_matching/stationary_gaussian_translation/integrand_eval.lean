module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.nf_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.integrand_map

public section

namespace HodgeAtoms

/-- Evaluation at a translation parameter `tau` commutes with taking the
`t`-coefficients of the several-root integrand: mapping the coefficients over
the polynomial ring in `s` by evaluation at `tau` gives the coefficient of the
integrand over `R` at the translated roots `eps_i + w_i tau`. -/
@[blueprint "stationary_gaussian_translation.integrand_eval"]
theorem stationaryGaussianTranslation_integrandEval {R ι : Type*} [CommRing R]
    [Algebra ℚ R] [Fintype ι] (w : ι → ℚˣ) (ε : ι → R) (z : Rˣ) (τ : R) (k : ℕ) :
    (PowerSeries.coeff k
      (weightedStationaryIntegrand (∑ i, ((w i : ℚ))) ((Fintype.card ι : ℚ))
        (∑ i, (Polynomial.C (ε i) +
          Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X))
        (Units.map Polynomial.C.toMonoidHom z)
        (weightedStationaryNormalFactor w
          (fun i => Polynomial.C (ε i) +
            Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) 0 1)).map
        (Polynomial.evalRingHom τ) =
      PowerSeries.coeff k
        (weightedStationaryIntegrand (∑ i, ((w i : ℚ))) ((Fintype.card ι : ℚ))
          (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z
          (weightedStationaryNormalFactor w
            (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z) 0 1) := by
  classical
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set NFS : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor w
      (fun i => Polynomial.C (ε i) +
        Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X) zS with hNFSdef
  set NFτ : PowerSeries R :=
    weightedStationaryNormalFactor w
      (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) z with hNFτdef
  set JS : PowerSeries (Polynomial (Polynomial R)) :=
    weightedStationaryIntegrand (∑ i, ((w i : ℚ))) ((Fintype.card ι : ℚ))
      (∑ i, (Polynomial.C (ε i) +
        Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)) zS NFS 0 1 with hJSdef
  set Jτ : PowerSeries (Polynomial R) :=
    weightedStationaryIntegrand (∑ i, ((w i : ℚ))) ((Fintype.card ι : ℚ))
      (∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ)) z NFτ 0 1 with hJτdef
  have hunit : Units.map (Polynomial.evalRingHom τ).toMonoidHom zS = z := by
    apply Units.ext
    show Polynomial.evalRingHom τ ((zS : Polynomial R)) = ((z : R))
    simp [hzSdef]
  have hρmap : Polynomial.evalRingHom τ
        (∑ i, (Polynomial.C (ε i) +
          Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)) =
      ∑ i, (ε i + algebraMap ℚ R ((w i : ℚ)) * τ) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
  have hNFmap2 : PowerSeries.map (Polynomial.evalRingHom τ) NFS = NFτ := by
    have h := weightedStationaryNormalFactor_map (Polynomial.evalRingHom τ)
      (fun q => RingHom.map_rat_algebraMap _ q) w
      (fun i => Polynomial.C (ε i) +
        Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X) zS
    rw [hunit] at h
    have hrootsfun : (fun i => Polynomial.evalRingHom τ
          (Polynomial.C (ε i) +
            Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)) =
        (fun i => ε i + algebraMap ℚ R ((w i : ℚ)) * τ) := by
      funext i
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
    rw [hrootsfun] at h
    rw [hNFSdef, hNFτdef]
    exact h
  have hIntMap := weightedStationaryIntegrand_map (Polynomial.evalRingHom τ)
    (fun q => RingHom.map_rat_algebraMap _ q) (∑ i, ((w i : ℚ)))
    ((Fintype.card ι : ℚ))
    (∑ i, (Polynomial.C (ε i) +
      Polynomial.C (algebraMap ℚ R ((w i : ℚ))) * Polynomial.X)) zS NFS 0 1
  rw [hunit] at hIntMap
  calc (PowerSeries.coeff k JS).map (Polynomial.evalRingHom τ) =
        PowerSeries.coeff k (PowerSeries.map
          (Polynomial.mapRingHom (Polynomial.evalRingHom τ)) JS) := by
        rw [PowerSeries.coeff_map]
        simp only [Polynomial.coe_mapRingHom]
    _ = PowerSeries.coeff k Jτ := by
        rw [hJSdef, hIntMap, hρmap, hNFmap2, map_one, hJτdef]

end HodgeAtoms
