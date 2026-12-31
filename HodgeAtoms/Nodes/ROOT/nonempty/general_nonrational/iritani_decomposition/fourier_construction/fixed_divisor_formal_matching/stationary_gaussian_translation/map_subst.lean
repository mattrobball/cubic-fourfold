module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse

public section

namespace HodgeAtoms

/-- Mapping power series coefficients along a ring homomorphism commutes with
substitution, in an algebra tower: the scalar coefficients of the substituted
series map through the second homomorphism. -/
@[blueprint "stationary_gaussian_translation.powerSeries_map_subst_gen"]
theorem powerSeries_map_subst_gen {A B A' B' : Type u_1} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A' A] [Algebra B' B] (Φ : A →+* B)
    (ψ : A' →+* B')
    (hcomm : ∀ x : A', Φ (algebraMap A' A x) = algebraMap B' B (ψ x))
    (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries A') :
    PowerSeries.map Φ (PowerSeries.subst a f) =
      PowerSeries.subst (PowerSeries.map Φ a) (PowerSeries.map ψ f) := by
  have haH : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have haH' : PowerSeries.HasSubst (PowerSeries.map Φ a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      show PowerSeries.constantCoeff (PowerSeries.map Φ a) = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero])
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' haH, PowerSeries.coeff_subst' haH',
    map_finsum Φ (PowerSeries.coeff_subst_finite' haH f n)]
  refine finsum_congr fun d => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, ← map_pow,
    PowerSeries.coeff_map, PowerSeries.coeff_map]

/-- Mapping power series coefficients along a ring homomorphism commutes with
substitution of a rational series: the scalar series is fixed by the identity
on the rationals. -/
@[blueprint "stationary_gaussian_translation.powerSeries_map_subst_genQ"]
theorem powerSeries_map_subst_genQ {A B : Type u_1} {B' : Type} [CommRing A] [CommRing B]
    [CommRing B'] [Algebra ℚ A] [Algebra B' B] (Φ : A →+* B) (ψ : ℚ →+* B')
    (hcomm : ∀ q : ℚ, Φ (algebraMap ℚ A q) = algebraMap B' B (ψ q))
    (a : PowerSeries A) (ha : PowerSeries.constantCoeff a = 0) (f : PowerSeries ℚ) :
    PowerSeries.map Φ (PowerSeries.subst a f) =
      PowerSeries.subst (PowerSeries.map Φ a) (PowerSeries.map ψ f) := by
  have haH : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have haH' : PowerSeries.HasSubst (PowerSeries.map Φ a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by
      show PowerSeries.constantCoeff (PowerSeries.map Φ a) = 0
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, ha, map_zero])
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_subst' haH, PowerSeries.coeff_subst' haH',
    map_finsum Φ (PowerSeries.coeff_subst_finite' haH f n)]
  refine finsum_congr fun d => ?_
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, hcomm, ← map_pow,
    PowerSeries.coeff_map, PowerSeries.coeff_map]

/-- Mapping the coefficients of a binomial series along a ring homomorphism
between rational algebras gives the binomial series over the target. -/
@[blueprint "stationary_gaussian_translation.powerSeries_map_binomialSeries"]
theorem powerSeries_map_binomialSeries {A B : Type u_1} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] (φ : A →+* B) (r : ℚ) :
    PowerSeries.map φ (PowerSeries.binomialSeries A r) =
      PowerSeries.binomialSeries B r := by
  ext n
  simp only [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff, Algebra.smul_def,
    map_mul, map_one, RingHom.map_rat_algebraMap]

/-- Mapping the coefficients of the inverse-of-unit series for a series with
constant coefficient `1` along a ring homomorphism commutes with taking that
inverse. -/
@[blueprint "stationary_gaussian_translation.powerSeries_map_invOfUnit_one"]
theorem powerSeries_map_invOfUnit_one {A B : Type u_1} [CommRing A] [CommRing B]
    (Φ : A →+* B) (F : PowerSeries A) (hF : PowerSeries.constantCoeff F = 1) :
    PowerSeries.map Φ (PowerSeries.invOfUnit F 1) =
      PowerSeries.invOfUnit (PowerSeries.map Φ F) 1 := by
  have hFmap : PowerSeries.constantCoeff (PowerSeries.map Φ F) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff, hF, map_one]
  have hunit : IsUnit (PowerSeries.map Φ F) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp [hFmap])
  apply hunit.mul_left_cancel
  rw [← map_mul, PowerSeries.mul_invOfUnit F 1 (by simp [hF]), map_one,
    PowerSeries.mul_invOfUnit (PowerSeries.map Φ F) 1 (by simp [hFmap])]

end HodgeAtoms
