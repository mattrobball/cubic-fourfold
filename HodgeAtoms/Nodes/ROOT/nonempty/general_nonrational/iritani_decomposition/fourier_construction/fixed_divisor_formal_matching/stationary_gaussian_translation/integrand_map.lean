module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.map_subst
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace HodgeAtoms

/-- Naturality of the weighted stationary integrand under a ring
homomorphism compatible with the rational algebra structures: mapping the
coefficients along the polynomial extension of the homomorphism maps the root
sum, the unit, the normal factor and the power-series factor along the
homomorphism. -/
@[blueprint "stationary_gaussian_translation.integrand_map"]
theorem weightedStationaryIntegrand_map {A B : Type u_1} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (Φ : A →+* B)
    (hΦ : ∀ q : ℚ, Φ (algebraMap ℚ A q) = algebraMap ℚ B q)
    (c q : ℚ) (ρs : A) (z : Aˣ) (NF : PowerSeries A) (M : ℤ) (P : PowerSeries A) :
    PowerSeries.map (Polynomial.mapRingHom Φ)
        (weightedStationaryIntegrand c q ρs z NF M P) =
      weightedStationaryIntegrand c q (Φ ρs) (Units.map Φ.toMonoidHom z)
        (PowerSeries.map Φ NF) M (PowerSeries.map Φ P) := by
  have hzInvMap : Φ (((z⁻¹ : Aˣ) : A)) =
      (((Units.map Φ.toMonoidHom z)⁻¹ : Bˣ) : B) := by simp
  set phaseA : PowerSeries (Polynomial A) := PowerSeries.mk fun k =>
    if k = 0 then 0 else
      Polynomial.monomial (k + 2) (algebraMap ℚ A
        (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseAdef
  set phaseB : PowerSeries (Polynomial B) := PowerSeries.mk fun k =>
    if k = 0 then 0 else
      Polynomial.monomial (k + 2) (algebraMap ℚ B
        (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseBdef
  have hphaseA0 : PowerSeries.constantCoeff phaseA = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hphaseAdef, PowerSeries.coeff_mk]
    simp
  have hphaseArg0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.C (-(((z⁻¹ : Aˣ) : A)))) * phaseA :
        PowerSeries (Polynomial A)) = 0 := by
    rw [map_mul, hphaseA0, mul_zero]
  have hphaseMap : PowerSeries.map (Polynomial.mapRingHom Φ) phaseA = phaseB := by
    rw [hphaseAdef, hphaseBdef]
    ext n
    simp only [PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs with hn
    · simp only [map_zero]
    · simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, hΦ]
  have hphaseArgMap : PowerSeries.map (Polynomial.mapRingHom Φ)
        (PowerSeries.C (Polynomial.C (-(((z⁻¹ : Aˣ) : A)))) * phaseA) =
      PowerSeries.C (Polynomial.C (-((((Units.map Φ.toMonoidHom z)⁻¹ : Bˣ) : B)))) *
        phaseB := by
    rw [map_mul, hphaseMap]
    congr 1
    rw [PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
    simp only [map_neg, hzInvMap]
  have harg0 : PowerSeries.constantCoeff
      (PowerSeries.C (Polynomial.C (algebraMap ℚ A c)) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial A)) :
        PowerSeries (Polynomial A)) = 0 := by
    rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X]
    simp only [zero_pow (show (2 : ℕ) ≠ 0 by norm_num), mul_zero, zero_mul]
  have hxMap : PowerSeries.map (Polynomial.mapRingHom Φ)
        (PowerSeries.C (Polynomial.C (algebraMap ℚ A c)) * PowerSeries.X ^ 2 *
          PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial A))) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ B c)) * PowerSeries.X ^ 2 *
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial B)) := by
    have hresc : PowerSeries.map (Polynomial.mapRingHom Φ)
          (PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial A))) =
        PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial B)) := by
      rw [← PowerSeries.rescale_map, PowerSeries.map_exp]
      simp only [map_neg, Polynomial.coe_mapRingHom, Polynomial.map_X]
    have hCmap : PowerSeries.map (Polynomial.mapRingHom Φ)
          (PowerSeries.C (Polynomial.C (algebraMap ℚ A c))) =
        PowerSeries.C (Polynomial.C (algebraMap ℚ B c)) := by
      rw [PowerSeries.map_C, Polynomial.coe_mapRingHom, Polynomial.map_C, hΦ]
    rw [map_mul, map_mul, map_pow, PowerSeries.map_X, hCmap, hresc]
  rw [weightedStationaryIntegrand_eq, weightedStationaryIntegrand_eq]
  simp only [map_mul]
  congr 1
  · congr 1
    · have hexp := powerSeries_map_subst_gen (Polynomial.mapRingHom Φ)
        (Polynomial.mapRingHom Φ)
        (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _
        hphaseArg0 (PowerSeries.exp (Polynomial A))
      rw [hexp, PowerSeries.map_exp, hphaseArgMap]
    · have hresc := (PowerSeries.rescale_map
        (Polynomial.mapRingHom Φ)
        (Polynomial.C (algebraMap ℚ A (1 - q / 2 - (M : ℚ)) -
          ρs * (((z⁻¹ : Aˣ) : A))) * Polynomial.X)
        (PowerSeries.exp (Polynomial A))).symm
      rw [hresc, PowerSeries.map_exp]
      congr 2
      rw [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_X]
      congr 1
      rw [map_sub, map_mul, hΦ, hzInvMap]
  · have hsub := powerSeries_map_subst_gen (Polynomial.mapRingHom Φ) Φ
      (fun x => by simp [Polynomial.algebraMap_apply]) _ harg0 (NF * P)
    rw [hsub, hxMap, map_mul]

end HodgeAtoms
