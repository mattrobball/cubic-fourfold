module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.«def».coeffwise_inner_derivative.api
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

public section

namespace HodgeAtoms

/-- The `s`-derivative of the several-root integrand for an abstract normal
factor satisfying the translation identity: it is the weight sum times `t`
times the bracket `partial_u (e^{-ut} J) - (u/z) e^{-ut} J`, where `J` is the
integrand with exponent shift `0` and factor `1`. -/
@[blueprint "stationary_gaussian_translation.integrand_derivative"]
theorem stationaryGaussianTranslation_integrandDerivative {R : Type*} [CommRing R]
    [Algebra ℚ R] (c q : ℚ) (ρs : Polynomial R) (z : (Polynomial R)ˣ)
    (NF : PowerSeries (Polynomial R))
    (hρ : Polynomial.derivative ρs = Polynomial.C (algebraMap ℚ R c))
    (hzInv0 : Polynomial.derivative ((((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) = 0)
    (hNF : coeffwiseUDerivative NF + PowerSeries.X ^ 2 * PowerSeries.derivative NF =
      -PowerSeries.X * (PowerSeries.C (ρs * (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R))) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (q / 2))) * NF) :
    coeffwiseInnerDerivative (weightedStationaryIntegrand c q ρs z NF 0 1) =
      PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) c)) * PowerSeries.X *
        (coeffwiseUDerivative
            (PowerSeries.rescale (-Polynomial.X)
                (PowerSeries.exp (Polynomial (Polynomial R))) *
              weightedStationaryIntegrand c q ρs z NF 0 1) -
          PowerSeries.C (Polynomial.C ((((z⁻¹ : (Polynomial R)ˣ) : Polynomial R)))) *
            (PowerSeries.C Polynomial.X *
              (PowerSeries.rescale (-Polynomial.X)
                  (PowerSeries.exp (Polynomial (Polynomial R))) *
                weightedStationaryIntegrand c q ρs z NF 0 1))) := by
  classical
  set zInvS : Polynomial R := (((z⁻¹ : (Polynomial R)ˣ) : Polynomial R)) with hzInvdef
  set Eu : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (-Polynomial.X) (PowerSeries.exp (Polynomial (Polynomial R)))
    with hEudef
  set resE : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale Polynomial.X (PowerSeries.exp (Polynomial (Polynomial R)))
    with hresdef
  set cC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) c)) with hcCdef
  set zinvC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C zInvS) with hzinvCdef
  set uC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C Polynomial.X with huCdef
  set xE : PowerSeries (Polynomial (Polynomial R)) :=
    cC * PowerSeries.X ^ 2 * Eu with hxdef
  set phaseE : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.mk fun k : ℕ =>
      if k = 0 then 0 else
        Polynomial.monomial (k + 2) (algebraMap ℚ (Polynomial R)
          (((k + 1 : ℕ) : ℚ) / ((k + 2).factorial : ℚ))) with hphaseEdef
  set phaseU : PowerSeries (Polynomial (Polynomial R)) :=
    coeffwiseUDerivative phaseE with hphaseUdef
  set eE : Polynomial R :=
    algebraMap ℚ (Polynomial R) (1 - q / 2 - ((0 : ℤ) : ℚ)) - ρs * zInvS with hedef
  set eC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C eE) with heCdef
  set rhoc : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (ρs * zInvS)) with hrhocdef
  set halfqC : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (algebraMap ℚ (Polynomial R) (q / 2))) with hhalfqdef
  set b1 : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.C (Polynomial.C (-zInvS)) * phaseE with hb1def
  set E1 : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.subst b1 (PowerSeries.exp (Polynomial (Polynomial R))) with hE1def
  set E2 : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.rescale (Polynomial.C eE * Polynomial.X)
      (PowerSeries.exp (Polynomial (Polynomial R))) with hE2def
  set SNF : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.subst xE NF with hSNFdef
  set NFp : PowerSeries (Polynomial (Polynomial R)) :=
    PowerSeries.subst xE (PowerSeries.derivative NF) with hNFpdef
  set J : PowerSeries (Polynomial (Polynomial R)) :=
    weightedStationaryIntegrand c q ρs z NF 0 1 with hJdef
  have halg : ∀ t : ℚ, algebraMap ℚ (Polynomial R) t =
      Polynomial.C (algebraMap ℚ R t) := by
    intro t
    rw [IsScalarTower.algebraMap_apply ℚ R (Polynomial R), Polynomial.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  have hderiv_alg : ∀ t : ℚ, Polynomial.derivative (algebraMap ℚ (Polynomial R) t) = 0 := by
    intro t
    rw [halg, Polynomial.derivative_C]
  have hzInv0' : Polynomial.derivative zInvS = 0 := hzInv0
  have hx0 : PowerSeries.constantCoeff xE = 0 := by simp [hxdef]
  have hxSubst : PowerSeries.HasSubst xE := PowerSeries.HasSubst.of_constantCoeff_zero hx0
  have hs_mul : ∀ F G : PowerSeries (Polynomial R),
      PowerSeries.subst xE (F * G) = PowerSeries.subst xE F * PowerSeries.subst xE G := by
    intro F G
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_mul, PowerSeries.coe_substAlgHom]
  have hs_add : ∀ F G : PowerSeries (Polynomial R),
      PowerSeries.subst xE (F + G) = PowerSeries.subst xE F + PowerSeries.subst xE G := by
    intro F G
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_add, PowerSeries.coe_substAlgHom]
  have hs_sub : ∀ F G : PowerSeries (Polynomial R),
      PowerSeries.subst xE (F - G) = PowerSeries.subst xE F - PowerSeries.subst xE G := by
    intro F G
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_sub, PowerSeries.coe_substAlgHom]
  have hs_neg : ∀ F : PowerSeries (Polynomial R),
      PowerSeries.subst xE (-F) = -PowerSeries.subst xE F := by
    intro F
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_neg, PowerSeries.coe_substAlgHom]
  have hs_pow : ∀ (F : PowerSeries (Polynomial R)) (n : ℕ),
      PowerSeries.subst xE (F ^ n) = (PowerSeries.subst xE F) ^ n := by
    intro F n
    rw [← PowerSeries.coe_substAlgHom hxSubst, map_pow, PowerSeries.coe_substAlgHom]
  have hs_C : ∀ c0 : Polynomial R, PowerSeries.subst xE (PowerSeries.C c0) =
      PowerSeries.C (Polynomial.C c0) := by
    intro c0
    refine PowerSeries.ext fun k => ?_
    rw [PowerSeries.coeff_subst' hxSubst]
    simp only [PowerSeries.coeff_C]
    rw [finsum_eq_single (fun d : ℕ => (if d = 0 then c0 else 0) •
        PowerSeries.coeff k (xE ^ d)) (0 : ℕ) (by intro d hd; simp [hd])]
    rcases k with _ | k <;>
      simp [Algebra.smul_def, PowerSeries.algebraMap_apply, Polynomial.algebraMap_apply]
  have hJeq : J = E1 * E2 * SNF := by
    rw [hJdef, weightedStationaryIntegrand_eq, mul_one, ← hzInvdef, ← hphaseEdef,
      ← hb1def, ← hE1def, ← hedef, ← hE2def, ← hcCdef, ← hEudef, ← hxdef, ← hSNFdef]
  have hphase0 : PowerSeries.constantCoeff phaseE = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hphaseEdef, PowerSeries.coeff_mk]
    simp
  have hb1const : PowerSeries.constantCoeff b1 = 0 := by simp [hb1def, hphase0]
  have hinnerC : ∀ c0 : Polynomial R,
      innerCoefficientDerivative (Polynomial.C c0) =
        Polynomial.C (Polynomial.derivative c0) := by
    intro c0
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_C]
    split_ifs <;> simp
  have hDphase : coeffwiseInnerDerivative phaseE = 0 := by
    refine PowerSeries.ext fun k => ?_
    rw [coeffwiseInnerDerivative_coeff, hphaseEdef, PowerSeries.coeff_mk]
    split_ifs with hk
    · refine Polynomial.ext fun i => ?_
      simp [innerCoefficientDerivative_coeff]
    · refine Polynomial.ext fun i => ?_
      simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_monomial,
        Finsupp.single_apply]
      split_ifs <;> simp only [hderiv_alg, map_zero, Polynomial.coeff_zero]
  have hDb1 : coeffwiseInnerDerivative b1 = 0 := by
    rw [hb1def, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_C, hinnerC, hDphase]
    simp only [Polynomial.derivative_neg, hzInv0', neg_zero, map_zero, zero_mul, mul_zero,
      add_zero]
  have hE1 : coeffwiseInnerDerivative E1 = 0 := by
    rw [hE1def, coeffwiseInnerDerivative_subst_exp b1
      (PowerSeries.HasSubst.of_constantCoeff_zero hb1const), hDb1, mul_zero]
  have heder : Polynomial.derivative eE =
      -(Polynomial.C (algebraMap ℚ R c)) * zInvS := by
    rw [hedef, Polynomial.derivative_sub, hderiv_alg, Polynomial.derivative_mul, hρ, hzInv0']
    simp only [mul_zero, add_zero, zero_sub, neg_mul]
  have hinner_e : innerCoefficientDerivative (Polynomial.C eE) =
      Polynomial.C (-(Polynomial.C (algebraMap ℚ R c)) * zInvS) := by
    rw [hinnerC, heder]
  have hinnerX : innerCoefficientDerivative (Polynomial.X : Polynomial (Polynomial R)) = 0 := by
    refine Polynomial.ext fun i => ?_
    simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_X]
    split_ifs <;> simp
  have hinnerp : innerCoefficientDerivative (Polynomial.C eE * Polynomial.X) =
      Polynomial.C (-(Polynomial.C (algebraMap ℚ R c)) * zInvS) * Polynomial.X := by
    rw [innerCoefficientDerivative_mul, hinner_e, hinnerX, mul_zero, add_zero]
  have hE2 : coeffwiseInnerDerivative E2 =
      (-(cC * zinvC * uC * PowerSeries.X)) * E2 := by
    rw [hE2def, coeffwiseInnerDerivative_rescale_exp, hinnerp]
    simp only [map_mul, map_neg, ← halg, ← hcCdef, ← hzinvCdef, ← huCdef]
    ring
  have hEu0 : coeffwiseInnerDerivative Eu = 0 := by
    have hnegX : innerCoefficientDerivative (-Polynomial.X : Polynomial (Polynomial R)) = 0 := by
      refine Polynomial.ext fun i => ?_
      simp only [innerCoefficientDerivative_coeff, Polynomial.coeff_neg, Polynomial.coeff_X]
      split_ifs <;> simp
    rw [hEudef, coeffwiseInnerDerivative_rescale_exp, hnegX]
    simp
  have hxD : coeffwiseInnerDerivative xE = 0 := by
    have hinnerCw : innerCoefficientDerivative
        (Polynomial.C (algebraMap ℚ (Polynomial R) c)) = 0 := by
      rw [hinnerC, hderiv_alg]
      simp
    rw [hxdef, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_mul,
      coeffwiseInnerDerivative_C]
    simp only [hinnerCw, map_zero, coeffwiseInnerDerivative_X_pow, hEu0, zero_mul, mul_zero,
      add_zero, zero_add]
  have hSNF_D : coeffwiseInnerDerivative SNF =
      PowerSeries.subst xE (coeffwiseUDerivative NF) := by
    rw [hSNFdef, coeffwiseInnerDerivative_subst NF xE hxSubst, hxD, mul_zero, add_zero]
  have hDJ : coeffwiseInnerDerivative J =
      (-(cC * zinvC * uC * PowerSeries.X)) * J +
        (E1 * E2) * PowerSeries.subst xE (coeffwiseUDerivative NF) := by
    rw [hJeq, coeffwiseInnerDerivative_mul, coeffwiseInnerDerivative_mul, hE1, hE2, hSNF_D]
    ring
  have hu : coeffwiseUDerivative Eu = -(PowerSeries.X * Eu) := by
    rw [hEudef]
    have harg : (-Polynomial.X : Polynomial (Polynomial R)) =
        Polynomial.C (-1) * Polynomial.X := by
      simp only [map_neg, Polynomial.C_1]
      exact (neg_one_mul (Polynomial.X : Polynomial (Polynomial R))).symm
    rw [harg, coeffwiseUDerivative_rescale_exp]
    have hC1 : PowerSeries.C (Polynomial.C (-1 : Polynomial R)) = -1 := by
      simp only [map_neg, Polynomial.C_1, map_one]
    rw [hC1]
    ring
  have hE1u : coeffwiseUDerivative E1 =
      (PowerSeries.C (Polynomial.C (-zInvS)) * phaseU) * E1 := by
    rw [hE1def, coeffwiseUDerivative_subst_exp b1 hb1const]
    congr 1
    rw [hb1def, coeffwiseUDerivative_mul, coeffwiseUDerivative_C]
    simp only [Polynomial.derivative_C, map_zero, zero_mul, zero_add, ← hphaseUdef]
  have hE2u : coeffwiseUDerivative E2 = (eC * PowerSeries.X) * E2 := by
    rw [hE2def, heCdef]
    exact coeffwiseUDerivative_rescale_exp eE
  have hxU : coeffwiseUDerivative xE = -(PowerSeries.X * xE) := by
    rw [hxdef, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, coeffwiseUDerivative_C,
      coeffwiseUDerivative_X_pow, hu]
    simp only [Polynomial.derivative_C, map_zero, zero_mul, mul_zero, add_zero, zero_add]
    ring
  have hNFpu : coeffwiseUDerivative SNF = NFp * (-(PowerSeries.X * xE)) := by
    rw [hSNFdef, coeffwiseUDerivative_subst NF xE hx0, hxU, hNFpdef]
    ring
  have hJu : coeffwiseUDerivative J =
      J * ((-zinvC) * phaseU + eC * PowerSeries.X) +
        (E1 * E2) * (NFp * (-(PowerSeries.X * xE))) := by
    rw [hJeq, coeffwiseUDerivative_mul, coeffwiseUDerivative_mul, hE1u, hE2u, hNFpu]
    simp only [map_neg, ← hzinvCdef]
    ring
  have hNF' : coeffwiseUDerivative NF + PowerSeries.X ^ 2 * PowerSeries.derivative NF =
      -PowerSeries.X * (PowerSeries.C (ρs * zInvS) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (q / 2))) * NF := hNF
  have hDNF : coeffwiseUDerivative NF =
      -PowerSeries.X * (PowerSeries.C (ρs * zInvS) +
        PowerSeries.C (algebraMap ℚ (Polynomial R) (q / 2))) * NF -
        PowerSeries.X ^ 2 * PowerSeries.derivative NF := by
    linear_combination hNF'
  have hsubstDNF : PowerSeries.subst xE (coeffwiseUDerivative NF) =
      -xE * (rhoc + halfqC) * SNF - xE ^ 2 * NFp := by
    rw [hDNF]
    simp only [hs_sub, hs_mul, hs_add, hs_neg, hs_pow, hs_C, PowerSeries.subst_X hxSubst,
      ← hrhocdef, ← hhalfqdef, ← hSNFdef, ← hNFpdef]
  have heC : eC = 1 - halfqC - rhoc := by
    have h1 : algebraMap ℚ (Polynomial R) (1 - q / 2 - ((0 : ℤ) : ℚ)) =
        1 - algebraMap ℚ (Polynomial R) (q / 2) := by
      rw [show (1 - q / 2 - ((0 : ℤ) : ℚ)) = 1 - q / 2 by norm_num, map_sub, map_one]
    rw [heCdef, hedef, hrhocdef, hhalfqdef, h1]
    simp only [map_sub, map_one]
  have hEu : Eu * resE = 1 := by
    rw [hEudef, hresdef, PowerSeries.exp_mul_exp_eq_exp_add]
    simp only [neg_add_cancel]
    refine PowerSeries.ext fun k => ?_
    rcases k with _ | k <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have halg2 : ∀ t : ℚ, algebraMap ℚ (Polynomial (Polynomial R)) t =
      Polynomial.C (algebraMap ℚ (Polynomial R) t) := by
    intro t
    rw [IsScalarTower.algebraMap_apply ℚ (Polynomial R) (Polynomial (Polynomial R)),
      Polynomial.algebraMap_apply, Algebra.algebraMap_self_apply]
  have hphase : phaseU = uC * resE - uC := by
    refine PowerSeries.ext fun k => ?_
    rcases k with _ | k
    · simp only [huCdef, hphaseUdef, coeffwiseUDerivative_coeff, hphaseEdef,
        PowerSeries.coeff_mk, if_pos rfl, map_zero, map_sub, hresdef,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        PowerSeries.coeff_C]
      simp
    · have hcast : algebraMap ℚ (Polynomial R) (((k + 2 : ℕ) : ℚ) /
            ((k + 3).factorial : ℚ)) * ((k + 3 : ℕ) : Polynomial R) =
          algebraMap ℚ (Polynomial R) (1 / ((k + 1 : ℕ).factorial : ℚ)) := by
        rw [show ((k + 3 : ℕ) : Polynomial R) =
            algebraMap ℚ (Polynomial R) ((k + 3 : ℕ) : ℚ) from
            (map_natCast (algebraMap ℚ (Polynomial R)) (k + 3)).symm, ← map_mul]
        congr 1
        rw [show (k + 3).factorial = (k + 3) * (k + 2).factorial from Nat.factorial_succ (k + 2),
          show (k + 2).factorial = (k + 2) * (k + 1).factorial from Nat.factorial_succ (k + 1)]
        push_cast
        field_simp
      simp only [huCdef, hphaseUdef, coeffwiseUDerivative_coeff, hphaseEdef,
        PowerSeries.coeff_mk, show ¬ (k + 1 = 0) by omega, if_false,
        Polynomial.derivative_monomial, show k + 1 + 2 - 1 = k + 2 from by omega, map_sub,
        PowerSeries.coeff_C_mul, hresdef, PowerSeries.coeff_rescale, PowerSeries.coeff_exp,
        PowerSeries.coeff_C, sub_zero]
      rw [hcast, halg2, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
  rw [hDJ, hsubstDNF, coeffwiseUDerivative_mul, hu, hJu, hJeq]
  linear_combination
    (cC * zinvC * uC * PowerSeries.X * (E1 * E2 * SNF)) * hEu +
    (-((E1 * E2 * SNF) * (rhoc + halfqC) + (E1 * E2 * NFp) * xE)) * hxdef +
    ((E1 * E2 * SNF) * (cC * PowerSeries.X * Eu * zinvC)) * hphase +
    (-((E1 * E2 * SNF) * (cC * PowerSeries.X ^ 2 * Eu))) * heC

end HodgeAtoms
