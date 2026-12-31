module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.one_root_formal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.nf_map
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The one-root translation identity at an affine root: for one root of
weight `w` moved affinely as `eps + w s` over the polynomial ring in `s`, the
coefficientwise derivative in `s` of the one-root normal factor plus `x^2`
times its series derivative is `-x (rho/z + 1/2)` times the normal factor,
where `rho` is the affine root and `z` is lifted from `R`. -/
@[blueprint "stationary_gaussian_translation.one_root"]
theorem stationaryGaussianTranslation_oneRoot {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ε : R) (z : Rˣ) :
    coeffwiseUDerivative
        (weightedStationaryNormalFactor (fun _ : Unit => w)
          (fun _ => Polynomial.C ε +
            Polynomial.C (algebraMap ℚ R (w : ℚ)) * Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) +
      PowerSeries.X ^ 2 * PowerSeries.derivative
        (weightedStationaryNormalFactor (fun _ : Unit => w)
          (fun _ => Polynomial.C ε +
            Polynomial.C (algebraMap ℚ R (w : ℚ)) * Polynomial.X)
          (Units.map Polynomial.C.toMonoidHom z)) =
    -PowerSeries.X *
      (PowerSeries.C ((Polynomial.C ε +
            Polynomial.C (algebraMap ℚ R (w : ℚ)) * Polynomial.X) *
          (((Units.map Polynomial.C.toMonoidHom z)⁻¹ : (Polynomial R)ˣ) :
            Polynomial R)) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (1 / 2))) *
      weightedStationaryNormalFactor (fun _ : Unit => w)
        (fun _ => Polynomial.C ε +
          Polynomial.C (algebraMap ℚ R (w : ℚ)) * Polynomial.X)
        (Units.map Polynomial.C.toMonoidHom z) := by
  classical
  set ρi : Polynomial R := Polynomial.C ε +
    Polynomial.C (algebraMap ℚ R (w : ℚ)) * Polynomial.X with hρdef
  set zS : (Polynomial R)ˣ := Units.map Polynomial.C.toMonoidHom z with hzSdef
  set zInvS : Polynomial R := (((zS⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set NF0 : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => Polynomial.X) zS with hNF0def
  set NFi : PowerSeries (Polynomial R) :=
    weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ρi) zS with hNFidef
  set Φ : Polynomial R →+* Polynomial R :=
    Polynomial.eval₂RingHom Polynomial.C ρi with hΦdef
  have hΦapply : ∀ p : Polynomial R, Φ p = Polynomial.eval₂ Polynomial.C ρi p :=
    fun p => rfl
  have hΦC : ∀ a : R, Φ (Polynomial.C a) = Polynomial.C a := by
    intro a
    rw [hΦapply]
    simp
  have hΦX : Φ Polynomial.X = ρi := by
    rw [hΦapply]
    simp
  have halg : ∀ q : ℚ, algebraMap ℚ (Polynomial R) q =
      Polynomial.C (algebraMap ℚ R q) := by
    intro q
    rw [IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  have hΦalg : ∀ q : ℚ, Φ (algebraMap ℚ (Polynomial R) q) =
      algebraMap ℚ (Polynomial R) q := by
    intro q
    rw [halg, hΦC, ← halg]
  have hzval : (zS : Polynomial R) = Polynomial.C (z : R) := by simp [hzSdef]
  have hzInvEq : zInvS = Polynomial.C (((z⁻¹ : Rˣ) : R)) := by
    simp [hzInvdef, hzSdef]
  have hΦzInv : Φ zInvS = zInvS := by
    rw [hzInvEq, hΦC, ← hzInvEq]
  have hz0 : Polynomial.derivative ((zS : Polynomial R)) = 0 := by
    rw [hzval]
    simp
  have hzinv0 : Polynomial.derivative zInvS = 0 := by
    rw [hzInvEq]
    simp
  have hderivρi : Polynomial.derivative ρi = algebraMap ℚ (Polynomial R) (w : ℚ) := by
    rw [halg (w : ℚ), hρdef]
    simp only [Polynomial.derivative_add, Polynomial.derivative_C, Polynomial.derivative_mul,
      Polynomial.derivative_X, zero_mul, mul_zero, zero_add, mul_one, add_zero]
  have hformal := stationaryGaussianTranslation_oneRootFormal w zS hz0 hzinv0
  have hNFmap : PowerSeries.map Φ NF0 = NFi := by
    have h := weightedStationaryNormalFactor_map Φ hΦalg
      (fun _ : Unit => w) (fun _ => Polynomial.X) zS
    have hunit : Units.map Φ.toMonoidHom zS = zS := by
      apply Units.ext
      show Φ ((zS : Polynomial R)) = ((zS : Polynomial R))
      rw [hzval, hΦC, ← hzval]
    rw [hunit] at h
    simp only [hΦX] at h
    rw [hNF0def, hNFidef]
    exact h
  have hDmap : coeffwiseUDerivative (PowerSeries.map Φ NF0) =
      PowerSeries.C (algebraMap ℚ (Polynomial R) (w : ℚ)) *
        PowerSeries.map Φ (coeffwiseUDerivative NF0) := by
    refine PowerSeries.ext fun k => ?_
    rw [coeffwiseUDerivative_coeff, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
      PowerSeries.coeff_map, coeffwiseUDerivative_coeff, hΦapply,
      Polynomial.derivative_eval₂_C, hderivρi, ← hΦapply]
    ring
  have hderivmap : PowerSeries.derivative (PowerSeries.map Φ NF0) =
      PowerSeries.map Φ (PowerSeries.derivative NF0) := by
    refine PowerSeries.ext fun k => ?_
    simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add,
      map_natCast, map_one]
  have hmap := congrArg (PowerSeries.map Φ) hformal
  simp only [← hNF0def, ← hzInvdef, map_add, map_mul, map_pow, map_neg,
    PowerSeries.map_X, PowerSeries.map_C, hΦX, hΦzInv, hΦalg] at hmap
  rw [← hNFmap, hDmap, hderivmap]
  have hCeq : PowerSeries.C (ρi * zInvS) =
      PowerSeries.C ρi * PowerSeries.C zInvS := map_mul _ _ _
  rw [hCeq]
  exact hmap

end HodgeAtoms
