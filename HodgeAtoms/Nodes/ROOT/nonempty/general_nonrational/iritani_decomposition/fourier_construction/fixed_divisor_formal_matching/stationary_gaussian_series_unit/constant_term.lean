module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series
public import TauCeti.RingTheory.LaurentSeries.Ramified
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
import HodgeAtoms.Nodes.«def».formal_gaussian_stationary_moments.api
import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api

public section

namespace HodgeAtoms

private theorem constantCoeff_subst_aux {S A : Type*} [CommRing S] [CommRing A] [Algebra S A]
    (a : PowerSeries A) (f : PowerSeries S) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst a f) =
      algebraMap S A (PowerSeries.constantCoeff f) :=
  PowerSeries.constantCoeff_subst_of_constantCoeff_zero ha f

private theorem constantCoeff_mk_aux {S : Type*} [CommRing S] (g : ℕ → S) :
    PowerSeries.constantCoeff (PowerSeries.mk g) = g 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]

private theorem constantCoeff_rescale_aux {S : Type*} [CommRing S] (a : S) (f : PowerSeries S) :
    PowerSeries.constantCoeff (PowerSeries.rescale a f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale, pow_zero,
    one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem constantCoeff_subst_exp_aux {S : Type*} [CommRing S] [Algebra ℚ S]
    (a : PowerSeries S) (ha : PowerSeries.constantCoeff a = 0) :
    PowerSeries.constantCoeff (PowerSeries.subst a (PowerSeries.exp S)) = 1 := by
  rw [constantCoeff_subst_aux a _ ha, PowerSeries.constantCoeff_exp, map_one]

/-- The even part of the one-root stationary Gaussian series on the constant input `1` has constant term `1`. -/
@[blueprint "stationary_gaussian_series_unit.constant_term"]
theorem stationaryGaussianSeries_unit_constantTerm {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (ρ : R) (z : Rˣ) :
    (LaurentSeries.contract 2 (weightedStationaryGaussianSeries (fun _ : Unit => w)
      (fun _ => ρ) (by simp) z (1 : LaurentSeries R)) 0).coeff 0 = 1 := by
  have hps : (1 : LaurentSeries R).powerSeriesPart = 1 := by
    ext n
    simp [LaurentSeries.powerSeriesPart_coeff, HahnSeries.coeff_one, PowerSeries.coeff_one]
  rw [LaurentSeries.coeff_contract, weightedStationaryGaussianSeries_eq]
  simp only [HahnSeries.order_one, hps, mul_one, Nat.cast_zero, Int.cast_zero, mul_zero,
    zero_mul, pow_zero, map_one, one_mul, add_zero, PNat.val_ofNat, Fin.val_zero]
  simp only [HahnSeries.single_zero_one, one_mul, PowerSeries.coeff_coe, lt_self_iff_false,
    if_false, Int.natAbs_zero, PowerSeries.coeff_mk, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    map_mul, map_add, map_neg, constantCoeff_subst_aux, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, PowerSeries.constantCoeff_exp, PowerSeries.binomialSeries_constantCoeff,
    bernoulliStirlingStationaryExpansion_constantCoeff, PowerSeries.constantCoeff_invOfUnit,
    Finset.univ_unique, Finset.prod_singleton, mul_zero, zero_mul, map_one, map_zero, mul_one,
    pow_two, pow_zero, Finset.sum_singleton, zpow_zero]
  simp only [constantCoeff_subst_exp_aux, constantCoeff_rescale_aux, PowerSeries.constantCoeff_exp,
    map_mul, map_neg, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_X, constantCoeff_mk_aux,
    constantCoeff_subst_aux, if_true, mul_zero, zero_mul, neg_zero, map_zero, map_one, mul_one,
    Polynomial.natDegree_one, Nat.zero_div, zero_add, Finset.sum_range_one,
    formalGaussianStationaryMoments_coeff, Polynomial.coe_one, Nat.mul_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, pow_zero, Nat.zero_sub, Nat.doubleFactorial,
    Nat.cast_one]

end HodgeAtoms
