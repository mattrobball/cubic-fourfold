module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.map_subst
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace HodgeAtoms

/-- Naturality of the weighted stationary normal factor under a ring
homomorphism compatible with the rational algebra structures: mapping the
coefficients of the normal factor maps each root and the unit along the
homomorphism. -/
@[blueprint "stationary_gaussian_translation.nf_map"]
theorem weightedStationaryNormalFactor_map {A B : Type u_1} {ι : Type*}
    [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B] [Fintype ι]
    (Φ : A →+* B) (hΦ : ∀ q : ℚ, Φ (algebraMap ℚ A q) = algebraMap ℚ B q)
    (w : ι → ℚˣ) (roots : ι → A) (z : Aˣ) :
    PowerSeries.map Φ (weightedStationaryNormalFactor w roots z) =
      weightedStationaryNormalFactor w (fun i => Φ (roots i))
        (Units.map Φ.toMonoidHom z) := by
  have hzvalMap : Φ (z : A) = ((Units.map Φ.toMonoidHom z : Bˣ) : B) := by simp
  have hzInvMap : Φ (((z⁻¹ : Aˣ) : A)) =
      (((Units.map Φ.toMonoidHom z)⁻¹ : Bˣ) : B) := by simp
  have hlog0 : PowerSeries.constantCoeff
      (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else
          (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp
  rw [weightedStationaryNormalFactor_eq, weightedStationaryNormalFactor_eq, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have haInvMap : PowerSeries.map Φ
        (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) =
      PowerSeries.C (algebraMap ℚ B (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X := by
    rw [map_mul, PowerSeries.map_C, PowerSeries.map_X, hΦ]
  have hyMap : PowerSeries.map Φ
        (PowerSeries.C (roots i) *
          (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) =
      PowerSeries.C (Φ (roots i)) *
        (PowerSeries.C (algebraMap ℚ B (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) := by
    rw [map_mul, PowerSeries.map_C, haInvMap]
  have hy0 : PowerSeries.constantCoeff
      (PowerSeries.C (roots i) *
        (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) :
        PowerSeries A) = 0 := by
    simp only [map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      mul_zero, zero_mul]
  have hroot0 : PowerSeries.constantCoeff
      (PowerSeries.C (-(roots i) * (((z⁻¹ : Aˣ) : A))) *
        PowerSeries.subst
          (PowerSeries.C (roots i) *
            (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X))
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else
              (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) :
        PowerSeries A) = 0 := by
    have hcc : PowerSeries.constantCoeff
        (PowerSeries.subst
          (PowerSeries.C (roots i) *
            (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X))
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else
              (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) :
          PowerSeries A) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hy0 _ hlog0
    rw [map_mul, hcc, mul_zero]
  have hrootMap : PowerSeries.map Φ
      (PowerSeries.C (-(roots i) * (((z⁻¹ : Aˣ) : A))) *
        PowerSeries.subst
          (PowerSeries.C (roots i) *
            (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X))
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else
              (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))) =
      PowerSeries.C (-(Φ (roots i)) * (((Units.map Φ.toMonoidHom z)⁻¹ : Bˣ) : B)) *
        PowerSeries.subst
          (PowerSeries.C (Φ (roots i)) *
            (PowerSeries.C (algebraMap ℚ B (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X))
          (PowerSeries.mk fun k : ℕ =>
            if k = 0 then (0 : ℚ) else
              (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ))) := by
    have hsub := powerSeries_map_subst_genQ Φ (RingHom.id ℚ)
      (fun q => hΦ q) _ hy0 (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
    simp only [PowerSeries.map_id, id_eq] at hsub
    rw [map_mul, hsub, hyMap]
    congr 1
    simp only [PowerSeries.map_C, map_neg, map_mul, hzInvMap, neg_mul]
  have hstir0 : PowerSeries.constantCoeff
      (PowerSeries.C (z : A) *
        (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 + PowerSeries.C (roots i) *
            (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1 :
        PowerSeries A) = 0 := by
    simp only [map_mul, PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_C,
      mul_zero, zero_mul]
  have hσMap : PowerSeries.map Φ
      (PowerSeries.C (z : A) *
        (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 + PowerSeries.C (roots i) *
            (PowerSeries.C (algebraMap ℚ A (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1) =
      PowerSeries.C ((Units.map Φ.toMonoidHom z : Bˣ) : B) *
        (PowerSeries.C (algebraMap ℚ B (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X) *
        PowerSeries.invOfUnit
          (1 + PowerSeries.C (Φ (roots i)) *
            (PowerSeries.C (algebraMap ℚ B (((w i)⁻¹ : ℚˣ) : ℚ)) * PowerSeries.X)) 1 := by
    rw [map_mul, map_mul, haInvMap]
    congr 1
    · rw [PowerSeries.map_C, hzvalMap]
    · rw [powerSeries_map_invOfUnit_one Φ _ (by simp [hy0]), map_add, map_one, hyMap]
  dsimp only
  rw [map_mul, map_mul]
  congr 1
  · congr 1
    · have hexp := powerSeries_map_subst_gen Φ Φ
        (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _ hroot0
        (PowerSeries.exp A)
      rw [hexp, PowerSeries.map_exp, hrootMap]
    · have hbinom := powerSeries_map_subst_gen Φ Φ
        (fun x => by simp only [Algebra.algebraMap_self, RingHom.id_apply]) _ hy0
        (PowerSeries.binomialSeries A (-1 / 2 : ℚ))
      rw [hbinom, hyMap, powerSeries_map_binomialSeries]
  · have hbern := powerSeries_map_subst_genQ Φ (RingHom.id ℚ)
      (fun q => hΦ q) _ hstir0 bernoulliStirlingStationaryExpansion
    simp only [PowerSeries.map_id, id_eq] at hbern
    rw [hbern, hσMap]

end HodgeAtoms
