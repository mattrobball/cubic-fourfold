module

public import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.api
public import HodgeAtoms.Nodes.Concepts.BernoulliStirlingStationaryExpansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.bernoulli_correction_series.api
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.qrr_operator_public.qrrCoefficient
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.MvPolynomial.Tower
public import TauCeti.RingTheory.PowerSeries.Binomial
public import TauCeti.RingTheory.PowerSeries.Exp.Subst
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
import HodgeAtoms.Nodes.«def».weighted_stationary_gaussian_series.log_remainder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.stationary_gaussian_translation.map_subst
import TauCeti.RingTheory.Binomial
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

public noncomputable section

open PowerSeries

namespace HodgeAtoms

/-- The rational coefficient of the term `(α, k, m)` of the exponent of the QRR operator. -/
def qrrCoeffRat (α : ℤ) (k m : ℕ) : ℚ :=
  if k = 0 then 0 else
    (-1 : ℚ) ^ k * ((k - 1).factorial : ℚ) * ((α : ℚ) ^ k)⁻¹ *
      (bernoulli m : ℚ) / (m.factorial : ℚ) * (-1 : ℚ) ^ (m + 1)

/-- The rational QRR coefficient maps to the complex QRR coefficient. -/
theorem qrrCoefficient_eq_rat (α : ℤ) (k m : ℕ) :
    algebraMap ℚ ℂ (qrrCoeffRat α k m) = QRR.qrrCoefficient α k m := by
  change ((qrrCoeffRat α k m : ℚ) : ℂ) = QRR.qrrCoefficient α k m
  unfold qrrCoeffRat QRR.qrrCoefficient QRR.twistParameter
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]
    push_cast
    ring

/-- The weight attached to an index of `Option ι` in the two-weight QRR normalization:
`1` on the distinguished trivial channel and `-1` on the roots of the normal bundle. -/
def qrrWeight {ι : Type*} (i : Option ι) : ℤ :=
  i.elim 1 (fun _ => -1)

/-- Substituting a scalar multiple of `X` into a power series rescales the coefficients. -/
theorem subst_C_mul_X_eq_rescale {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (c : S) (F : PowerSeries R) :
    PowerSeries.subst (PowerSeries.C c * PowerSeries.X : PowerSeries S) F =
      PowerSeries.rescale c (PowerSeries.map (algebraMap R S) F) := by
  have hsmul : (PowerSeries.C c * PowerSeries.X : PowerSeries S) =
      c • (PowerSeries.X : PowerSeries S) := by
    rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
    simp
  have hcX : PowerSeries.HasSubst (c • (PowerSeries.X : PowerSeries S)) :=
    PowerSeries.HasSubst.smul_X' (A := S) (R := S) c
  rw [hsmul, PowerSeries.rescale_eq_subst]
  rw [PowerSeries.map_algebraMap_eq_subst_X (S := S) F]
  rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X' (R := S)) hcX F]
  rw [PowerSeries.subst_X hcX]

/-- The coefficient of a scalar-multiple substitution. -/
theorem coeff_subst_C_mul_X {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (c : S) (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.subst (PowerSeries.C c * PowerSeries.X : PowerSeries S) F) =
      c ^ n * algebraMap R S (PowerSeries.coeff n F) := by
  rw [subst_C_mul_X_eq_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_map]

/-- The rational identity matching one term of the Bernoulli correction series against the
corresponding QRR coefficient and binomial-negation choose factor. -/
theorem bernoulliCorrection_coeff_mul_choose_neg (α : ℤ) (n i : ℕ) (hi : i < n) :
    -(PowerSeries.coeff (i + 1) bernoulliCorrectionSeries) *
        Ring.choose (-((i + 1 : ℕ) : ℚ)) (n - 1 - i) * ((α : ℚ) ^ n)⁻¹ =
      -(qrrCoeffRat α n (i + 2) / ((n - 1 - i).factorial : ℚ)) := by
  set l : ℕ := n - 1 - i with hl
  have hn0 : n ≠ 0 := by omega
  have hchoose : Ring.choose (-((i + 1 : ℕ) : ℚ)) l =
      (-1 : ℚ) ^ l * ((n - 1).choose l : ℚ) := by
    have hneg : -((i + 1 : ℕ) : ℚ) = -((i : ℚ)) - 1 := by push_cast; ring
    rw [hneg, TauCeti.Ring.choose_neg_natCast_sub_one (R := ℚ) i l]
    have hil : i + l = n - 1 := by omega
    rw [hil]
  rw [hchoose]
  by_cases hodd : Odd (i + 1)
  · have hbc : PowerSeries.coeff (i + 1) bernoulliCorrectionSeries =
        bernoulli (i + 2) / (((i + 2 : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ)) := by
      rw [bernoulliCorrectionSeries_coeff, if_pos hodd]
    rw [hbc, qrrCoeffRat, if_neg hn0]
    rw [show i + 2 + 1 = i + 3 by omega]
    rw [Nat.cast_choose (K := ℚ) (by omega : l ≤ n - 1)]
    rw [show n - 1 - l = i by omega]
    have hfac : ((i + 2).factorial : ℚ) =
        ((i + 2 : ℕ) : ℚ) * ((i + 1 : ℕ) : ℚ) * (i.factorial : ℚ) := by
      rw [show i + 2 = i + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      push_cast
      ring
    rw [hfac]
    have hneg1 : (-1 : ℚ) ^ (i + 1) = -1 := hodd.neg_one_pow
    have hn : (-1 : ℚ) ^ n = - (-1 : ℚ) ^ l := by
      rw [show n = l + (i + 1) by omega, pow_add, hneg1]
      ring
    have hneg3 : (-1 : ℚ) ^ (i + 3) = -1 := by
      rw [show i + 3 = (i + 1) + 2 by omega, pow_add, hneg1]
      norm_num
    rw [hn, hneg3]
    have hfl : (l.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero l
    have hfi : (i.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have hi1 : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hi2 : ((i + 2 : ℕ) : ℚ) ≠ 0 := by positivity
    field_simp [hfl, hfi, hi1, hi2]
  · have hzero : PowerSeries.coeff (i + 1) bernoulliCorrectionSeries = 0 := by
      rw [bernoulliCorrectionSeries_coeff, if_neg hodd]
    have hodd2 : Odd (i + 2) := by
      rcases Nat.not_odd_iff_even.mp hodd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hber : bernoulli (i + 2) = 0 := bernoulli_eq_zero_of_odd hodd2 (by omega)
    rw [hzero, qrrCoeffRat, if_neg hn0, hber]
    simp

/-- The contribution of a single weighted root to the negative QRR exponent. -/
def qrrNegExpOneRoot {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℤ) (ε : R) (z : Rˣ) : PowerSeries R :=
  PowerSeries.mk fun k =>
    if k = 0 then 0 else
      - ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
          algebraMap ℚ R (qrrCoeffRat α k lm.2 / (lm.1.factorial : ℚ)) *
            ε ^ lm.1 * (((z ^ ((lm.2 : ℤ) - 1) : Rˣ)) : R)

/-- The normal factor of one weighted root, written in terms of an integer weight. -/
def oneRootNormalFactor {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℤ) (ε : R) (z : Rˣ) : PowerSeries R :=
  let aInv : PowerSeries R :=
    PowerSeries.C (algebraMap ℚ R ((α : ℚ)⁻¹)) * PowerSeries.X
  let y : PowerSeries R := PowerSeries.C ε * aInv
  let rootPhase : PowerSeries R :=
    PowerSeries.C (-ε * ↑(z⁻¹ : Rˣ)) *
      PowerSeries.subst y (PowerSeries.mk fun k : ℕ =>
        if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)))
  PowerSeries.subst rootPhase (PowerSeries.exp R) *
    PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
    PowerSeries.subst
      (PowerSeries.C (z : R) * aInv * PowerSeries.invOfUnit (1 + y) 1)
      bernoulliStirlingStationaryExpansion

/-- The one-root normal factor agrees with the weighted normal factor of a single unit root. -/
theorem oneRootNormalFactor_eq_weightedUnit {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℚˣ) (α : ℤ) (hw : (w : ℚ) = (α : ℚ)) (ε : R) (z : Rˣ) :
    oneRootNormalFactor α ε z =
      weightedStationaryNormalFactor (fun _ : Unit => w) (fun _ => ε) z := by
  rw [weightedStationaryNormalFactor_eq]
  simp only [Finset.univ_unique, Finset.prod_singleton]
  rw [oneRootNormalFactor]
  dsimp only
  have hinv : (((w⁻¹ : ℚˣ) : ℚ)) = ((α : ℚ))⁻¹ := by
    rw [← hw, Units.val_inv_eq_inv_val]
  rw [hinv]

/-- The exponential of the negative QRR exponent of one weighted root is its normal factor. -/
theorem subst_qrrNegExpOneRoot {R : Type*} [CommRing R] [Algebra ℚ R]
    (α : ℤ) (ε : R) (z : Rˣ) :
    PowerSeries.subst (qrrNegExpOneRoot α ε z) (PowerSeries.exp R) =
      oneRootNormalFactor α ε z := by
  classical
  set c : R := algebraMap ℚ R ((α : ℚ)⁻¹) with hc
  set zInv : R := ((z⁻¹ : Rˣ) : R) with hzInv
  set zVal : R := (z : R) with hzVal
  set aInv : PowerSeries R := PowerSeries.C c * PowerSeries.X with haInv
  set y : PowerSeries R := PowerSeries.C ε * aInv with hy
  set s : PowerSeries R := PowerSeries.C zVal * aInv * PowerSeries.invOfUnit (1 + y) 1 with hs
  set LQ : PowerSeries ℚ := PowerSeries.mk fun k : ℕ =>
    if k = 0 then (0 : ℚ) else (-1 : ℚ) ^ (k + 1) / ((k : ℚ) * (k + 1 : ℕ)) with hLQ
  set E0 : PowerSeries R := PowerSeries.C (-ε * zInv) * PowerSeries.subst y LQ with hE0
  set E1 : PowerSeries R := PowerSeries.C (algebraMap ℚ R (-1 / 2 : ℚ)) *
      PowerSeries.subst y (PowerSeries.log ℚ) with hE1
  set E2 : PowerSeries R := PowerSeries.subst s (-bernoulliCorrectionSeries) with hE2
  have hy_eq : y = PowerSeries.C (ε * c) * PowerSeries.X := by
    rw [hy, haInv, map_mul]
    ring
  have hs_eq : s = PowerSeries.C (zVal * c) * PowerSeries.X *
      PowerSeries.invOfUnit (1 + y) 1 := by
    rw [hs, haInv, map_mul]
    ring
  have hy0 : PowerSeries.constantCoeff y = 0 := by simp [hy_eq]
  have hs0 : PowerSeries.constantCoeff s = 0 := by
    rw [hs_eq]; simp
  have hLQ0 : PowerSeries.constantCoeff LQ = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hLQ, PowerSeries.coeff_mk]
    simp
  have hnegBcal0 : PowerSeries.constantCoeff (-bernoulliCorrectionSeries) = 0 := by
    rw [map_neg, bernoulliCorrectionSeries_constantCoeff, neg_zero]
  have hE0_0 : PowerSeries.constantCoeff E0 = 0 := by
    rw [hE0, map_mul]
    have hsub : PowerSeries.constantCoeff (PowerSeries.subst y LQ) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hy0 LQ hLQ0
    rw [hsub, mul_zero]
  have hE1_0 : PowerSeries.constantCoeff E1 = 0 := by
    rw [hE1, map_mul]
    have hlog0 : PowerSeries.constantCoeff (PowerSeries.log ℚ) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_log]
      simp
    have hsub : PowerSeries.constantCoeff (PowerSeries.subst y (PowerSeries.log ℚ)) = 0 :=
      PowerSeries.constantCoeff_subst_eq_zero hy0 _ hlog0
    rw [hsub, mul_zero]
  have hE2_0 : PowerSeries.constantCoeff E2 = 0 := by
    rw [hE2]
    exact PowerSeries.constantCoeff_subst_eq_zero hs0 _ hnegBcal0
  have hc_pow : ∀ n : ℕ, c ^ n = algebraMap ℚ R (((α : ℚ) ^ n)⁻¹) := by
    intro n
    rw [hc, ← map_pow, inv_pow]
  have hzpow0 : (((z ^ (((0 : ℕ) : ℤ) - 1) : Rˣ)) : R) = zInv := by
    simp [hzInv]
  have hzpow1 : (((z ^ (((1 : ℕ) : ℤ) - 1) : Rˣ)) : R) = 1 := by
    simp
  have hzpow_nat : ∀ k : ℕ,
      (((z ^ (((k + 1 : ℕ) : ℤ)) : Rˣ)) : R) = zVal ^ (k + 1) := by
    intro k
    rw [zpow_natCast]
    rw [show ((z ^ (k + 1) : Rˣ) : R) = (z : R) ^ (k + 1) from
      Units.val_pow_eq_pow_val (a := z) (n := k + 1)]
  have hE : qrrNegExpOneRoot α ε z = E0 + E1 + E2 := by
    ext k
    rcases k with _ | n
    · have hq0 : PowerSeries.coeff 0 (qrrNegExpOneRoot α ε z) = 0 := by
        rw [qrrNegExpOneRoot, PowerSeries.coeff_mk]
        simp
      have hsum0 : PowerSeries.coeff 0 (E0 + E1 + E2) = 0 := by
        rw [map_add, map_add, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply,
          PowerSeries.coeff_zero_eq_constantCoeff_apply]
        simp [hE0_0, hE1_0, hE2_0]
      rw [hq0, hsum0]
    · set A : ℕ → ℕ → R := fun l m =>
          algebraMap ℚ R (qrrCoeffRat α (n + 1) m / (l.factorial : ℚ)) *
            ε ^ l * (((z ^ ((m : ℤ) - 1) : Rˣ)) : R) with hA
      have A_apply : ∀ l m : ℕ, A l m =
          algebraMap ℚ R (qrrCoeffRat α (n + 1) m / (l.factorial : ℚ)) *
            ε ^ l * (((z ^ ((m : ℤ) - 1) : Rˣ)) : R) := by
        intro l m
        rw [hA]
      have hqcoeff : PowerSeries.coeff (n + 1) (qrrNegExpOneRoot α ε z) =
          - ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), A lm.1 lm.2 := by
        rw [qrrNegExpOneRoot, PowerSeries.coeff_mk]
        simp only [show n + 1 ≠ 0 by omega, ite_false]
        rfl
      have hsplit : (∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), A lm.1 lm.2) =
          (∑ l ∈ Finset.range (n + 1), A l (n + 2 - l)) + A (n + 1) 1 + A (n + 2) 0 := by
        rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun l m => A l m) (n + 2)]
        change (∑ l ∈ Finset.range (n + 2 + 1), A l (n + 2 - l)) = _
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show n + 2 - (n + 1) = 1 by omega, show n + 2 - (n + 2) = 0 by omega]
      have hE_coeff : PowerSeries.coeff (n + 1) (qrrNegExpOneRoot α ε z) =
          - (∑ l ∈ Finset.range (n + 1), A l (n + 2 - l)) - A (n + 1) 1 - A (n + 2) 0 := by
        rw [hqcoeff, hsplit]
        ring
      have hcoeff_LQ : PowerSeries.coeff (n + 1) LQ =
          (-1 : ℚ) ^ (n + 2) / (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)) := by
        rw [hLQ, PowerSeries.coeff_mk]
        simp only [show n + 1 ≠ 0 by omega, ite_false]
      have hE0c : PowerSeries.coeff (n + 1) E0 = - A (n + 2) 0 := by
        rw [hE0, PowerSeries.coeff_C_mul, hy_eq, coeff_subst_C_mul_X, hcoeff_LQ]
        rw [A_apply, hzpow0]
        have hrat : ((((α : ℚ) ^ (n + 1))⁻¹) *
            ((-1 : ℚ) ^ (n + 2) / (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)))) =
            (qrrCoeffRat α (n + 1) 0 / ((n + 2).factorial : ℚ)) := by
          rw [qrrCoeffRat]
          simp only [show n + 1 ≠ 0 by omega, ite_false]
          simp only [bernoulli_zero, Nat.cast_one, div_one, pow_one, mul_one, Nat.sub_zero]
          rw [show n + 1 - 1 = n by omega]
          have hfac : ((n + 2).factorial : ℚ) =
              ((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ) * (n.factorial : ℚ) := by
            rw [show n + 2 = n + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
            push_cast
            ring
          rw [hfac]
          have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hne2 : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
          have hfne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          have hsign : (-1 : ℚ) ^ (n + 2) = (-1 : ℚ) ^ (n + 1) * (-1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          rw [hsign]
          field_simp [hne1, hne2, hfne]
          norm_num
          try ring
        rw [mul_pow, hc_pow (n + 1)]
        rw [show (-ε * zInv) * ((ε ^ (n + 1) * algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹)) *
              algebraMap ℚ R ((-1 : ℚ) ^ (n + 2) /
                (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)))) =
            algebraMap ℚ R ((((α : ℚ) ^ (n + 1))⁻¹) *
              ((-1 : ℚ) ^ (n + 2) / (((n + 1 : ℕ) : ℚ) * ((n + 2 : ℕ) : ℚ)))) *
              (- (ε ^ (n + 2) * zInv)) from by
          rw [map_mul]
          rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          ring]
        rw [hrat]
        ring
      have hE1c : PowerSeries.coeff (n + 1) E1 = - A (n + 1) 1 := by
        rw [hE1, PowerSeries.coeff_C_mul, hy_eq, coeff_subst_C_mul_X]
        rw [PowerSeries.coeff_log]
        simp only [show n + 1 ≠ 0 by omega, ite_false]
        rw [show algebraMap ℚ ℚ ((-1 : ℚ) ^ (n + 1 + 1) / ((n + 1 : ℕ) : ℚ)) =
            (-1 : ℚ) ^ (n + 2) / ((n + 1 : ℕ) : ℚ) from by
          rw [show n + 1 + 1 = n + 2 by omega]
          simp]
        rw [A_apply, hzpow1]
        have hrat : (-1 / 2 : ℚ) * ((((α : ℚ) ^ (n + 1))⁻¹) *
            ((-1 : ℚ) ^ (n + 2) / ((n + 1 : ℕ) : ℚ))) =
            -(qrrCoeffRat α (n + 1) 1 / ((n + 1).factorial : ℚ)) := by
          rw [qrrCoeffRat]
          simp only [show n + 1 ≠ 0 by omega, ite_false]
          simp only [bernoulli_one, Nat.cast_one, div_one, pow_one, mul_one, Nat.sub_zero]
          rw [show n + 1 - 1 = n by omega]
          have hfac : ((n + 1).factorial : ℚ) = ((n + 1 : ℕ) : ℚ) * (n.factorial : ℚ) := by
            rw [Nat.factorial_succ]
            push_cast
            ring
          rw [hfac]
          have hne1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have hfne : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
          have hsign : (-1 : ℚ) ^ (n + 2) = (-1 : ℚ) ^ (n + 1) * (-1) := by
            rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
          rw [hsign]
          field_simp [hne1, hfne]
          norm_num
          try ring
        rw [mul_pow, hc_pow (n + 1)]
        rw [show algebraMap ℚ R (-1 / 2 : ℚ) *
              ((ε ^ (n + 1) * algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹)) *
                algebraMap ℚ R ((-1 : ℚ) ^ (n + 2) / ((n + 1 : ℕ) : ℚ))) =
            algebraMap ℚ R ((-1 / 2 : ℚ) * ((((α : ℚ) ^ (n + 1))⁻¹) *
              ((-1 : ℚ) ^ (n + 2) / ((n + 1 : ℕ) : ℚ)))) * ε ^ (n + 1) from by
          rw [map_mul, map_mul]
          ring]
        rw [hrat, map_neg]
        ring
      have hs_coeff : ∀ d l : ℕ,
          PowerSeries.coeff (d + l) (s ^ d) =
            algebraMap ℚ R (Ring.choose (-((d : ℕ) : ℚ)) l) *
              (zVal * c) ^ d * (ε * c) ^ l := by
        intro d l
        have h1y : PowerSeries.constantCoeff (1 + y) = 1 := by simp [hy0]
        have hpow : s ^ d = PowerSeries.C ((zVal * c) ^ d) *
            (PowerSeries.X ^ d * (PowerSeries.invOfUnit (1 + y) 1) ^ d) := by
          rw [hs_eq, mul_pow, mul_pow, ← map_pow]
          ring
        rw [hpow, PowerSeries.coeff_C_mul]
        rw [show d + l = l + d by omega, PowerSeries.coeff_X_pow_mul]
        have hQ : (PowerSeries.invOfUnit (1 + y) 1) ^ d =
            PowerSeries.subst (PowerSeries.C (ε * c) * PowerSeries.X)
              (PowerSeries.binomialSeries R (-((d : ℕ) : ℚ))) := by
          rw [← PowerSeries.binomialPow_neg_natCast (R := ℚ) h1y d]
          rw [PowerSeries.binomialPow_def]
          rw [show (1 : PowerSeries R) + y - 1 = y by ring]
          rw [hy_eq]
        rw [hQ, coeff_subst_C_mul_X]
        rw [PowerSeries.binomialSeries_coeff]
        simp [Algebra.smul_def, mul_assoc, mul_comm, mul_left_comm]
      have hE2c : PowerSeries.coeff (n + 1) E2 =
          - ∑ l ∈ Finset.range (n + 1), A l (n + 2 - l) := by
        rw [hE2]
        have hsHas : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero hs0
        rw [PowerSeries.coeff_subst' hsHas (-bernoulliCorrectionSeries) (n + 1)]
        have hsupp : Function.support (fun d : ℕ =>
            PowerSeries.coeff d (-bernoulliCorrectionSeries) •
              PowerSeries.coeff (n + 1) (s ^ d)) ⊆
            ↑(Finset.range (n + 2)) := by
          intro d hd
          simp only [Function.mem_support, ne_eq] at hd
          by_contra hnot
          have hnot' : ¬ d < n + 2 := by simpa using hnot
          have hdgt : n + 1 < d := by omega
          apply hd
          have hord := PowerSeries.le_order_pow_of_constantCoeff_eq_zero d hs0
          have hzero : PowerSeries.coeff (n + 1) (s ^ d) = 0 :=
            (PowerSeries.le_order_iff.mp hord) (n + 1) (by exact_mod_cast hdgt)
          simp [hzero]
        rw [finsum_eq_sum_of_support_subset _ hsupp]
        rw [Finset.sum_range_succ']
        have hterm0 : PowerSeries.coeff 0 (-bernoulliCorrectionSeries) •
            PowerSeries.coeff (n + 1) (s ^ 0) = 0 := by
          have h0 : PowerSeries.coeff 0 (-bernoulliCorrectionSeries) = 0 := by
            rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, hnegBcal0]
          simp [h0]
        rw [hterm0, add_zero]
        rw [← Finset.sum_neg_distrib]
        rw [← Finset.sum_range_reflect (fun l => - A l (n + 2 - l)) (n + 1)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hklt : k < n + 1 := Finset.mem_range.mp hk
        rw [show n + 1 - 1 - k = n - k by omega]
        rw [show n + 2 - (n - k) = k + 2 by omega]
        rw [A_apply (n - k) (k + 2)]
        rw [show n + 1 = (k + 1) + (n - k) by omega]
        rw [hs_coeff (k + 1) (n - k)]
        rw [show k + 1 + (n - k) = n + 1 by omega]
        have hz : (((z ^ (((k + 2 : ℕ) : ℤ) - 1) : Rˣ)) : R) = zVal ^ (k + 1) := by
          rw [show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega]
          exact hzpow_nat k
        rw [hz]
        have hrat := bernoulliCorrection_coeff_mul_choose_neg α (n + 1) k hklt
        rw [show n + 1 - 1 - k = n - k by omega] at hrat
        rw [Algebra.smul_def]
        rw [show PowerSeries.coeff (k + 1) (-bernoulliCorrectionSeries) =
            -PowerSeries.coeff (k + 1) bernoulliCorrectionSeries from by simp]
        rw [map_neg]
        rw [mul_pow, mul_pow]
        have hcprod : c ^ (k + 1) * c ^ (n - k) =
            algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹) := by
          rw [← pow_add, show k + 1 + (n - k) = n + 1 by omega, hc_pow]
        have hQC : algebraMap ℚ R (-(PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
            algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
            algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹) =
            algebraMap ℚ R (-(qrrCoeffRat α (n + 1) (k + 2) /
              ((n - k).factorial : ℚ))) := by
          calc
            algebraMap ℚ R (-(PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
                algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
                algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹)
                = algebraMap ℚ R (-(PowerSeries.coeff (k + 1) bernoulliCorrectionSeries) *
                    Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k) *
                      ((α : ℚ) ^ (n + 1))⁻¹) := by
                  rw [← map_mul, ← map_mul]
            _ = algebraMap ℚ R (-(qrrCoeffRat α (n + 1) (k + 2) /
                  ((n - k).factorial : ℚ))) := by
                  rw [hrat]
        calc
          -(algebraMap ℚ R (PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
              (algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
                (zVal ^ (k + 1) * c ^ (k + 1)) * (ε ^ (n - k) * c ^ (n - k)))
              = -(algebraMap ℚ R (PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
                  (algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
                    (zVal ^ (k + 1) * ε ^ (n - k) * (c ^ (k + 1) * c ^ (n - k)))) := by
                    ring
            _ = -(algebraMap ℚ R (PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
                  (algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
                    (zVal ^ (k + 1) * ε ^ (n - k) *
                      algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹))) := by
                    rw [hcprod]
            _ = (algebraMap ℚ R (-(PowerSeries.coeff (k + 1) bernoulliCorrectionSeries)) *
                  algebraMap ℚ R (Ring.choose (-((k + 1 : ℕ) : ℚ)) (n - k)) *
                    algebraMap ℚ R (((α : ℚ) ^ (n + 1))⁻¹)) *
                  (zVal ^ (k + 1) * ε ^ (n - k)) := by
                    rw [← map_neg]; ring
            _ = algebraMap ℚ R (-(qrrCoeffRat α (n + 1) (k + 2) /
                  ((n - k).factorial : ℚ))) * (zVal ^ (k + 1) * ε ^ (n - k)) := by
                    rw [hQC]
            _ = -(algebraMap ℚ R (qrrCoeffRat α (n + 1) (k + 2) /
                  ((n - k).factorial : ℚ)) * ε ^ (n - k) * zVal ^ (k + 1)) := by
                    rw [map_neg]; ring
      have hsum_coeff : PowerSeries.coeff (n + 1) (E0 + E1 + E2) =
          PowerSeries.coeff (n + 1) E0 + PowerSeries.coeff (n + 1) E1 +
            PowerSeries.coeff (n + 1) E2 := by
        rw [map_add, map_add]
      rw [hsum_coeff, hE0c, hE1c, hE2c, hE_coeff]
      ring
  have hE_subst : PowerSeries.subst (qrrNegExpOneRoot α ε z) (PowerSeries.exp R) =
      PowerSeries.subst E0 (PowerSeries.exp R) *
        (PowerSeries.subst E1 (PowerSeries.exp R) *
          PowerSeries.subst E2 (PowerSeries.exp R)) := by
    rw [hE]
    rw [show E0 + E1 + E2 = E0 + (E1 + E2) by ring]
    rw [PowerSeries.subst_exp_add (PowerSeries.HasSubst.of_constantCoeff_zero hE0_0)
      (PowerSeries.HasSubst.of_constantCoeff_zero (by
        change PowerSeries.constantCoeff (E1 + E2) = 0
        rw [map_add, hE1_0, hE2_0, add_zero]))]
    rw [PowerSeries.subst_exp_add (PowerSeries.HasSubst.of_constantCoeff_zero hE1_0)
      (PowerSeries.HasSubst.of_constantCoeff_zero hE2_0)]
  have hE1_subst : PowerSeries.subst E1 (PowerSeries.exp R) =
      PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) := by
    have hlog : PowerSeries.subst y (PowerSeries.log ℚ) = (1 + y).logOf := by
      rw [HodgeAtoms.subst_log_logOf y hy0]
    have hE1eq : E1 = (-1 / 2 : ℚ) • (1 + y).logOf := by
      rw [hE1, hlog]
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply]
    rw [hE1eq]
    rw [show PowerSeries.subst ((-1 / 2 : ℚ) •
        (1 + y).logOf) (PowerSeries.exp R) =
        PowerSeries.subst ((-1 / 2 : ℚ) • (1 + y).logOf) (PowerSeries.exp R) from rfl]
    have h1y : PowerSeries.constantCoeff (1 + y) = 1 := by simp [hy0]
    rw [PowerSeries.subst_exp_smul_logOf h1y (-1 / 2 : ℚ)]
    rw [PowerSeries.binomialPow_def]
    rw [show (1 : PowerSeries R) + y - 1 = y by ring]
  have hE2_subst : PowerSeries.subst E2 (PowerSeries.exp R) =
      PowerSeries.subst s bernoulliStirlingStationaryExpansion := by
    rw [hE2]
    have hnegBcalHas : PowerSeries.HasSubst (-bernoulliCorrectionSeries) :=
      PowerSeries.HasSubst.of_constantCoeff_zero hnegBcal0
    have hsHas : PowerSeries.HasSubst s := PowerSeries.HasSubst.of_constantCoeff_zero hs0
    conv_rhs => rw [bernoulliStirlingStationaryExpansion_eq]
    rw [PowerSeries.subst_comp_subst_apply hnegBcalHas hsHas (PowerSeries.exp ℚ)]
    rw [← PowerSeries.map_exp (algebraMap ℚ R)]
    rw [PowerSeries.map_algebraMap_eq_subst_X (S := R) (PowerSeries.exp ℚ)]
    rw [PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.X' (R := R))
      (PowerSeries.HasSubst.of_constantCoeff_zero hE2_0) (PowerSeries.exp ℚ)]
    rw [PowerSeries.subst_X (PowerSeries.HasSubst.of_constantCoeff_zero hE2_0)]
  calc
    PowerSeries.subst (qrrNegExpOneRoot α ε z) (PowerSeries.exp R)
        = PowerSeries.subst E0 (PowerSeries.exp R) *
            (PowerSeries.subst E1 (PowerSeries.exp R) *
              PowerSeries.subst E2 (PowerSeries.exp R)) := hE_subst
    _ = PowerSeries.subst E0 (PowerSeries.exp R) *
            (PowerSeries.subst y (PowerSeries.binomialSeries R (-1 / 2 : ℚ)) *
              PowerSeries.subst s bernoulliStirlingStationaryExpansion) := by
          rw [hE1_subst, hE2_subst]
    _ = oneRootNormalFactor α ε z := by
          rw [oneRootNormalFactor]
          dsimp only
          rw [← hc, ← hzInv, ← haInv, ← hy, ← hs, ← hLQ, ← hE0]
          ring

/-- The negative QRR exponent in the Chern-class variables: the trivial channel and the
Chern character of the normal bundle. -/
def qrrNegExpSeries (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (ch : Fin r → R) (z : Rˣ) : PowerSeries R :=
  PowerSeries.mk fun k =>
    if k = 0 then 0 else
      - ∑ α : Option Unit,
          ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
            algebraMap ℚ R (qrrCoeffRat (qrrWeight α) k lm.2) *
              (Option.elim α
                (if lm.1 = 0 then (1 : R) else 0)
                (fun _ => MvPolynomial.aeval ch
                  ((TauCeti.chernCharacterPolynomial r lm.1).map (algebraMap ℚ R)))) *
              (((z ^ ((lm.2 : ℤ) - 1) : Rˣ)) : R)

/-- The negative QRR exponent expanded over the roots of the normal bundle. -/
def qrrNegExpSeriesRoots (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (z : Rˣ) : PowerSeries (MvPolynomial (Fin r) R) :=
  ∑ i : Option (Fin r),
    qrrNegExpOneRoot (qrrWeight i)
      (i.elim 0 (fun j => MvPolynomial.X j))
      (Units.map MvPolynomial.C.toMonoidHom z)

/-- The exponential of the root-expanded negative QRR exponent is the weighted stationary normal
factor of the roots `0, X₁, ..., Xᵣ`. -/
theorem subst_qrrNegExpSeriesRoots (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R] (z : Rˣ) :
    PowerSeries.subst (qrrNegExpSeriesRoots r R z)
        (PowerSeries.exp (MvPolynomial (Fin r) R)) =
      weightedStationaryNormalFactor
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 (fun j => MvPolynomial.X j))
        (Units.map MvPolynomial.C.toMonoidHom z) := by
  let S := MvPolynomial (Fin r) R
  let zS : Sˣ := Units.map MvPolynomial.C.toMonoidHom z
  let roots : Option (Fin r) → S := fun i => i.elim 0 (fun j => MvPolynomial.X j)
  have hhas : ∀ i : Option (Fin r), PowerSeries.HasSubst
      (qrrNegExpOneRoot (qrrWeight i) (roots i) zS) := by
    intro i
    apply PowerSeries.HasSubst.of_constantCoeff_zero
    change PowerSeries.constantCoeff (qrrNegExpOneRoot (qrrWeight i) (roots i) zS) = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qrrNegExpOneRoot, PowerSeries.coeff_mk]
    simp
  rw [qrrNegExpSeriesRoots]
  change PowerSeries.subst
      (∑ i : Option (Fin r), qrrNegExpOneRoot (qrrWeight i) (roots i) zS)
      (PowerSeries.exp S) = weightedStationaryNormalFactor
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1)) roots zS
  rw [TauCeti.subst_exp_sum (s := Finset.univ)
    (f := fun i : Option (Fin r) => qrrNegExpOneRoot (qrrWeight i) (roots i) zS)
    (fun i _ => hhas i)]
  rw [weightedStationaryNormalFactor_eq]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [subst_qrrNegExpOneRoot]
  rw [oneRootNormalFactor]
  dsimp only
  have hinv : (((((i.elim 1 (fun _ => -1)) : ℚˣ)⁻¹ : ℚˣ) : ℚ)) =
      ((qrrWeight i : ℚ))⁻¹ := by
    cases i with
    | none => simp [qrrWeight]
    | some j => simp [qrrWeight]
  rw [hinv]

/-- The Chern character polynomial evaluated at the elementary symmetric functions of the roots
is the normalized power sum of the roots. -/
theorem esymmAlgEquiv_chernCharacterPolynomial_val (r : ℕ) (R : Type*) [CommRing R]
    [Algebra ℚ R] (l : ℕ) :
    (MvPolynomial.symmetricSubalgebra (Fin r) R).val
        (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
          ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
      algebraMap ℚ (MvPolynomial (Fin r) R) ((l.factorial : ℚ)⁻¹) *
        ∑ j : Fin r, (MvPolynomial.X j) ^ l := by
  let S := MvPolynomial (Fin r) R
  let s : Multiset S := Finset.univ.val.map (MvPolynomial.X : Fin r → S)
  have hval : (MvPolynomial.symmetricSubalgebra (Fin r) R).val
      (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
      MvPolynomial.aeval (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i + 1))
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R)) := by
    rw [MvPolynomial.esymmAlgEquiv_apply]
    exact MvPolynomial.esymmAlgHom_apply _
  rw [hval]
  rw [MvPolynomial.aeval_map_algebraMap (A := R) (B := S)
    (x := fun i : Fin r => MvPolynomial.esymm (Fin r) R (i + 1))
    (p := TauCeti.chernCharacterPolynomial r l)]
  have hfun : (fun i : Fin r => MvPolynomial.esymm (Fin r) R (i + 1)) =
      (fun j : Fin r => s.esymm (j + 1)) := by
    funext j
    rw [show MvPolynomial.esymm (Fin r) R (j + 1) = s.esymm (j + 1) from by
      rw [MvPolynomial.esymm_eq_multiset_esymm]]
  rw [hfun]
  rw [Multiset.aeval_esymm_chernCharacterPolynomial s (by simp [s])]
  congr 2
  simp [s, Multiset.map_map, Function.comp_def]

/-- Evaluation of a symmetric polynomial in the roots at the Chern classes `ch`. -/
def esymmEvalAlgHom (r : ℕ) (R : Type*) [CommRing R] (ch : Fin r → R) :
    MvPolynomial.symmetricSubalgebra (Fin r) R →ₐ[R] R :=
  (MvPolynomial.aeval ch).comp
    (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)).symm.toAlgHom

/-- The negative QRR exponent as a power series in the symmetric subalgebra of the roots. -/
def qrrNegExpSeriesSym (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (z : Rˣ) : PowerSeries (MvPolynomial.symmetricSubalgebra (Fin r) R) :=
  let A := MvPolynomial.symmetricSubalgebra (Fin r) R
  let zA : Aˣ := Units.map (algebraMap R A).toMonoidHom z
  PowerSeries.mk fun k =>
    if k = 0 then 0 else
      - ∑ α : Option Unit,
          ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (k + 1),
            algebraMap ℚ A (qrrCoeffRat (qrrWeight α) k lm.2) *
              (Option.elim α
                (if lm.1 = 0 then (1 : A) else 0)
                (fun _ => MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
                  ((TauCeti.chernCharacterPolynomial r lm.1).map (algebraMap ℚ R)))) *
              (((zA ^ ((lm.2 : ℤ) - 1) : Aˣ)) : A)

/-- A ring homomorphism preserving a unit preserves all its integer powers. -/
theorem map_units_coe_zpow {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (u : Aˣ) (v : Bˣ) (h : φ (u : A) = (v : B)) (e : ℤ) :
    φ (((u ^ e : Aˣ)) : A) = ((v ^ e : Bˣ) : B) := by
  let f : Aˣ →* Bˣ := Units.map φ.toMonoidHom
  have hf : f u = v := by
    apply Units.ext
    simpa [f] using h
  have hpow : f (u ^ e) = v ^ e := by
    rw [map_zpow f u e, hf]
  have hcoeeq : ((f (u ^ e) : Bˣ) : B) = φ (((u ^ e : Aˣ)) : A) := rfl
  rw [← hcoeeq, hpow]

/-- Evaluating the symmetric QRR exponent at the Chern classes gives the Chern-class series. -/
theorem map_esymmEvalAlgHom_qrrNegExpSeriesSym (r : ℕ) (R : Type*) [CommRing R]
    [Algebra ℚ R] (ch : Fin r → R) (z : Rˣ) :
    PowerSeries.map (esymmEvalAlgHom r R ch) (qrrNegExpSeriesSym r R z) =
      qrrNegExpSeries r R ch z := by
  let evalR : MvPolynomial.symmetricSubalgebra (Fin r) R →+* R :=
    esymmEvalAlgHom r R ch
  have heval_rat : ∀ q : ℚ,
      evalR (algebraMap ℚ (MvPolynomial.symmetricSubalgebra (Fin r) R) q) =
      algebraMap ℚ R q := by
    intro q
    rw [IsScalarTower.algebraMap_apply (R := ℚ) (S := R)
      (A := MvPolynomial.symmetricSubalgebra (Fin r) R) q]
    change (esymmEvalAlgHom r R ch)
      (algebraMap R (MvPolynomial.symmetricSubalgebra (Fin r) R) (algebraMap ℚ R q)) =
      algebraMap ℚ R q
    rw [(esymmEvalAlgHom r R ch).commutes (algebraMap ℚ R q)]
    simp
  have heval_ch : ∀ l : ℕ,
      evalR (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
          ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
      MvPolynomial.aeval ch
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R)) := by
    intro l
    change (esymmEvalAlgHom r R ch)
        (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
          ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) = _
    simp only [esymmEvalAlgHom, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
    rw [AlgEquiv.symm_apply_apply]
  have hzA : evalR
      (Units.map (algebraMap R (MvPolynomial.symmetricSubalgebra (Fin r) R)).toMonoidHom z :
        MvPolynomial.symmetricSubalgebra (Fin r) R) = (z : R) := by
    change (esymmEvalAlgHom r R ch)
      (algebraMap R (MvPolynomial.symmetricSubalgebra (Fin r) R) (z : R)) = (z : R)
    rw [(esymmEvalAlgHom r R ch).commutes (z : R)]
    simp
  have heval_zpow : ∀ e : ℤ,
      evalR
        ((((Units.map (algebraMap R (MvPolynomial.symmetricSubalgebra (Fin r) R)).toMonoidHom z :
            (MvPolynomial.symmetricSubalgebra (Fin r) R)ˣ) ^ e :
          (MvPolynomial.symmetricSubalgebra (Fin r) R)ˣ) :
          MvPolynomial.symmetricSubalgebra (Fin r) R)) =
      (((z ^ e : Rˣ)) : R) := by
    intro e
    exact map_units_coe_zpow evalR
      (Units.map (algebraMap R (MvPolynomial.symmetricSubalgebra (Fin r) R)).toMonoidHom z)
      z hzA e
  ext k
  rw [PowerSeries.coeff_map]
  rcases k with _ | n
  · simp [qrrNegExpSeriesSym, qrrNegExpSeries, PowerSeries.coeff_mk]
  · rw [qrrNegExpSeriesSym, qrrNegExpSeries]
    simp only [PowerSeries.coeff_mk, show n + 1 ≠ 0 by omega, ite_false]
    rw [map_neg]
    simp only [map_sum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun lm _ => ?_
    rw [map_mul, map_mul, heval_rat (qrrCoeffRat (qrrWeight α) (n + 1) lm.2),
      heval_zpow ((lm.2 : ℤ) - 1)]
    cases α with
    | none => simp
    | some u =>
      cases u
      simp only [Option.elim]
      rw [heval_ch lm.1]

/-- Expanding the symmetric QRR exponent back into the roots gives the root series. -/
theorem map_val_qrrNegExpSeriesSym (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (z : Rˣ) :
    PowerSeries.map (MvPolynomial.symmetricSubalgebra (Fin r) R).val
        (qrrNegExpSeriesSym r R z) =
      qrrNegExpSeriesRoots r R z := by
  let A := MvPolynomial.symmetricSubalgebra (Fin r) R
  let S := MvPolynomial (Fin r) R
  let zS : Sˣ := Units.map MvPolynomial.C.toMonoidHom z
  let zA : Aˣ := Units.map (algebraMap R A).toMonoidHom z
  let root : Option (Fin r) → S := fun i => i.elim 0 (fun j => MvPolynomial.X j)
  have hval_rat : ∀ q : ℚ, A.val (algebraMap ℚ A q) = algebraMap ℚ S q := by
    intro q
    rw [IsScalarTower.algebraMap_apply (R := ℚ) (S := R) (A := A) q]
    change algebraMap R S (algebraMap ℚ R q) = algebraMap ℚ S q
    exact (IsScalarTower.algebraMap_apply (R := ℚ) (S := R) (A := S) q).symm
  have hval_z : A.val (zA : A) = (zS : S) := by
    change algebraMap R S (z : R) = MvPolynomial.C (z : R)
    rw [MvPolynomial.algebraMap_eq]
  have hval_zpow : ∀ e : ℤ, A.val (((zA ^ e : Aˣ)) : A) =
      (((zS ^ e : Sˣ)) : S) :=
    fun e => map_units_coe_zpow A.val zA zS hval_z e
  have hval_ch : ∀ l : ℕ,
      A.val (MvPolynomial.esymmAlgEquiv (Fin r) R (Fintype.card_fin r)
        ((TauCeti.chernCharacterPolynomial r l).map (algebraMap ℚ R))) =
      algebraMap ℚ S ((l.factorial : ℚ)⁻¹) *
        ∑ j : Fin r, (MvPolynomial.X j) ^ l :=
    fun l => esymmAlgEquiv_chernCharacterPolynomial_val r R l
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map]
  rcases k with _ | n
  · have h1 : PowerSeries.coeff 0 (qrrNegExpSeriesSym r R z) = 0 := by
      rw [qrrNegExpSeriesSym, PowerSeries.coeff_mk]
      simp
    have h2 : PowerSeries.coeff 0 (qrrNegExpSeriesRoots r R z) = 0 := by
      rw [qrrNegExpSeriesRoots, map_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [qrrNegExpOneRoot, PowerSeries.coeff_mk]
      simp
    rw [h1, h2, map_zero]
  · have hL : A.val (PowerSeries.coeff (n + 1) (qrrNegExpSeriesSym r R z)) =
        - ∑ α : Option Unit,
            ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
              algebraMap ℚ S (qrrCoeffRat (qrrWeight α) (n + 1) lm.2) *
                (Option.elim α (if lm.1 = 0 then (1 : S) else 0)
                  (fun _ => algebraMap ℚ S ((lm.1.factorial : ℚ)⁻¹) *
                    ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1)) *
                (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
      rw [qrrNegExpSeriesSym]
      simp only [PowerSeries.coeff_mk, show n + 1 ≠ 0 by omega, ite_false]
      rw [map_neg]
      simp only [map_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ =>
        Finset.sum_congr rfl fun lm _ => ?_
      rw [map_mul, map_mul, hval_rat, hval_zpow]
      cases α with
      | none => simp [Option.elim]
      | some u =>
        cases u
        simp only [Option.elim]
        rw [hval_ch lm.1]
    have hR : PowerSeries.coeff (n + 1) (qrrNegExpSeriesRoots r R z) =
        - ∑ i : Option (Fin r),
            ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
              algebraMap ℚ S (qrrCoeffRat (qrrWeight i) (n + 1) lm.2 /
                  (lm.1.factorial : ℚ)) * (root i) ^ lm.1 *
                (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
      rw [qrrNegExpSeriesRoots]
      rw [map_sum]
      simp_rw [qrrNegExpOneRoot, PowerSeries.coeff_mk]
      simp only [show n + 1 ≠ 0 by omega, ite_false]
      rw [Finset.sum_neg_distrib]
    change A.val (PowerSeries.coeff (n + 1) (qrrNegExpSeriesSym r R z)) =
      PowerSeries.coeff (n + 1) (qrrNegExpSeriesRoots r R z)
    rw [hL, hR]
    congr 1
    rw [Fintype.sum_option]
    rw [Fintype.sum_option]
    simp only [Fintype.sum_unique]
    have hA : (∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
          algebraMap ℚ S (qrrCoeffRat (qrrWeight (none : Option Unit)) (n + 1) lm.2) *
            (Option.elim (none : Option Unit) (if lm.1 = 0 then (1 : S) else 0)
              (fun _ => algebraMap ℚ S ((lm.1.factorial : ℚ)⁻¹) *
                ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1)) *
            (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S)) =
        ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
          algebraMap ℚ S (qrrCoeffRat (qrrWeight (none : Option Unit)) (n + 1) lm.2 /
              (lm.1.factorial : ℚ)) * (root (none : Option (Fin r))) ^ lm.1 *
            (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
      refine Finset.sum_congr rfl fun lm _ => ?_
      simp only [Option.elim, root, qrrWeight, Option.elim_none]
      by_cases hl : lm.1 = 0
      · simp [hl]
      · simp [hl]
    have hB : (∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
          algebraMap ℚ S (qrrCoeffRat (qrrWeight (some () : Option Unit)) (n + 1) lm.2) *
            (Option.elim (some () : Option Unit) (if lm.1 = 0 then (1 : S) else 0)
              (fun _ => algebraMap ℚ S ((lm.1.factorial : ℚ)⁻¹) *
                ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1)) *
            (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S)) =
        ∑ j : Fin r, ∑ lm ∈ Finset.HasAntidiagonal.antidiagonal (n + 2),
          algebraMap ℚ S (qrrCoeffRat (qrrWeight (some j)) (n + 1) lm.2 /
              (lm.1.factorial : ℚ)) * (root (some j)) ^ lm.1 *
            (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun lm _ => ?_
      simp only [Option.elim, root, qrrWeight, Option.elim_some]
      have hrat : qrrCoeffRat (-1) (n + 1) lm.2 * ((lm.1.factorial : ℚ)⁻¹) =
          qrrCoeffRat (-1) (n + 1) lm.2 / ((lm.1.factorial : ℚ)) := by ring
      calc
        algebraMap ℚ S (qrrCoeffRat (-1) (n + 1) lm.2) *
            (algebraMap ℚ S ((lm.1.factorial : ℚ)⁻¹) *
              ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1) *
            (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S)
            = (algebraMap ℚ S (qrrCoeffRat (-1) (n + 1) lm.2 *
                ((lm.1.factorial : ℚ)⁻¹)) *
                ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1) *
                (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
                rw [map_mul]; ring
        _ = (algebraMap ℚ S (qrrCoeffRat (-1) (n + 1) lm.2 /
                ((lm.1.factorial : ℚ))) *
                ∑ j : Fin r, (MvPolynomial.X j) ^ lm.1) *
                (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
                rw [hrat]
        _ = ∑ j : Fin r,
              algebraMap ℚ S (qrrCoeffRat (-1) (n + 1) lm.2 /
                  ((lm.1.factorial : ℚ))) * (MvPolynomial.X j) ^ lm.1 *
                (((zS ^ ((lm.2 : ℤ) - 1) : Sˣ)) : S) := by
                rw [Finset.mul_sum, Finset.sum_mul]
    rw [hA, hB]
    rfl

/-- The weighted stationary normal factor as a power series in the symmetric subalgebra. -/
def weightedStationaryNormalFactorSym (r : ℕ) (R : Type*) [CommRing R] [Algebra ℚ R]
    (z : Rˣ) : PowerSeries (MvPolynomial.symmetricSubalgebra (Fin r) R) :=
  PowerSeries.subst (qrrNegExpSeriesSym r R z)
    (PowerSeries.exp (MvPolynomial.symmetricSubalgebra (Fin r) R))

/-- Expanding the symmetric normal factor to the roots gives the weighted normal factor. -/
theorem map_val_weightedStationaryNormalFactorSym (r : ℕ) (R : Type*) [CommRing R]
    [Algebra ℚ R] (z : Rˣ) :
    PowerSeries.map (MvPolynomial.symmetricSubalgebra (Fin r) R).val
        (weightedStationaryNormalFactorSym r R z) =
      weightedStationaryNormalFactor
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 (fun j => MvPolynomial.X j))
        (Units.map MvPolynomial.C.toMonoidHom z) := by
  have hqrr0 : PowerSeries.constantCoeff (qrrNegExpSeriesSym r R z) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qrrNegExpSeriesSym, PowerSeries.coeff_mk]
    simp
  rw [weightedStationaryNormalFactorSym]
  rw [powerSeries_map_subst_gen
    (A := MvPolynomial.symmetricSubalgebra (Fin r) R)
    (B := MvPolynomial (Fin r) R)
    (A' := MvPolynomial.symmetricSubalgebra (Fin r) R)
    (B' := MvPolynomial (Fin r) R)
    (Φ := (MvPolynomial.symmetricSubalgebra (Fin r) R).val)
    (ψ := (MvPolynomial.symmetricSubalgebra (Fin r) R).val)
    (hcomm := by intro x; simp)
    (a := qrrNegExpSeriesSym r R z) (ha := hqrr0)
    (f := PowerSeries.exp (MvPolynomial.symmetricSubalgebra (Fin r) R))]
  rw [map_val_qrrNegExpSeriesSym]
  rw [PowerSeries.map_exp]
  exact subst_qrrNegExpSeriesRoots r R z

/-- Every coefficient of the weighted stationary normal factor is symmetric in the roots. -/
theorem coeff_weightedStationaryNormalFactor_isSymmetric (r : ℕ) (R : Type*) [CommRing R]
    [Algebra ℚ R] (z : Rˣ) (k : ℕ) :
    (PowerSeries.coeff k
      (weightedStationaryNormalFactor
        (fun i : Option (Fin r) => i.elim 1 (fun _ => -1))
        (fun i : Option (Fin r) => i.elim 0 (fun j => MvPolynomial.X j))
        (Units.map MvPolynomial.C.toMonoidHom z))).IsSymmetric := by
  have h := map_val_weightedStationaryNormalFactorSym r R z
  rw [← h, PowerSeries.coeff_map]
  exact (MvPolynomial.mem_symmetricSubalgebra _).mp
    (PowerSeries.coeff k (weightedStationaryNormalFactorSym r R z)).property

/-- Evaluation at the Chern classes sends the symmetric stationary normal factor to the
exponential of the Chern-class QRR exponent. -/
theorem map_esymmEvalAlgHom_weightedStationaryNormalFactorSym (r : ℕ) (R : Type*)
    [CommRing R] [Algebra ℚ R] (ch : Fin r → R) (z : Rˣ) :
    PowerSeries.map (esymmEvalAlgHom r R ch) (weightedStationaryNormalFactorSym r R z) =
      PowerSeries.subst (qrrNegExpSeries r R ch z) (PowerSeries.exp R) := by
  have hqrr0 : PowerSeries.constantCoeff (qrrNegExpSeriesSym r R z) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, qrrNegExpSeriesSym, PowerSeries.coeff_mk]
    simp
  rw [weightedStationaryNormalFactorSym]
  rw [powerSeries_map_subst_gen
    (A := MvPolynomial.symmetricSubalgebra (Fin r) R)
    (B := R)
    (A' := MvPolynomial.symmetricSubalgebra (Fin r) R)
    (B' := R)
    (Φ := (esymmEvalAlgHom r R ch : MvPolynomial.symmetricSubalgebra (Fin r) R →+* R))
    (ψ := (esymmEvalAlgHom r R ch : MvPolynomial.symmetricSubalgebra (Fin r) R →+* R))
    (hcomm := by intro x; simp)
    (a := qrrNegExpSeriesSym r R z) (ha := hqrr0)
    (f := PowerSeries.exp (MvPolynomial.symmetricSubalgebra (Fin r) R))]
  rw [map_esymmEvalAlgHom_qrrNegExpSeriesSym]
  rw [PowerSeries.map_exp]

end HodgeAtoms

