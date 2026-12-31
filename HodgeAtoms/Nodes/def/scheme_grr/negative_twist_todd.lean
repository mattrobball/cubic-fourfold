module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Exp.Derivative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

public section

namespace HodgeAtoms.SchemeGRR

open PowerSeries

/-- The coefficient of `X^n` in `E^j * B^(n+1)`, where `E = exp (-X)` and
`B` is the Todd (Bernoulli prime) power series over `ℚ`, is `1` if `j = 0`
and `0` otherwise, whenever `j ≤ n`. -/
@[blueprint "HodgeAtoms.SchemeGRR.negativeTwistTodd"]
theorem negativeTwistTodd (n j : ℕ) (hj : j ≤ n) :
    coeff n ((rescale (-1 : ℚ) (exp ℚ)) ^ j * bernoulli'PowerSeries ℚ ^ (n + 1)) =
      if j = 0 then 1 else 0 := by
  set E := rescale (-1 : ℚ) (exp ℚ) with hEdef
  set B := bernoulli'PowerSeries ℚ with hBdef
  have hBE : B * (1 - E) = X := TauCeti.bernoulli'PowerSeries_mul_one_sub_exp_neg ℚ
  have hEderiv : PowerSeries.derivative E = -E := by
    rw [hEdef, PowerSeries.derivative_rescale_exp]
    simp
  have hderiv1mE : PowerSeries.derivative (1 - E) = E := by
    rw [map_sub, hEderiv]
    simp
  have hdiff : B * PowerSeries.derivative (1 - E)
      + (1 - E) * PowerSeries.derivative B = 1 := by
    have hleib := (PowerSeries.derivative (R := ℚ)).leibniz B (1 - E)
    have h1 : PowerSeries.derivative (B * (1 - E)) = 1 := by
      rw [hBE]
      exact PowerSeries.derivative_X
    rw [hleib] at h1
    simpa [smul_eq_mul] using h1
  have hXB : (X : PowerSeries ℚ) * PowerSeries.derivative B = B + X * B - B ^ 2 := by
    have h2 : (1 - E) * PowerSeries.derivative B = 1 - B * E := by
      rw [hderiv1mE] at hdiff
      linear_combination hdiff
    calc (X : PowerSeries ℚ) * PowerSeries.derivative B
        = B * ((1 - E) * PowerSeries.derivative B) := by
          rw [← hBE]
          ring
      _ = B * (1 - B * E) := by rw [h2]
      _ = B + X * B - B ^ 2 := by linear_combination B * hBE
  have hrec : ∀ m : ℕ, coeff (m + 1) (B ^ (m + 2)) = coeff m (B ^ (m + 1)) := by
    intro m
    have hpow : (X : PowerSeries ℚ) * PowerSeries.derivative (B ^ (m + 1)) =
        ((m + 1 : ℕ) : PowerSeries ℚ) * (B ^ (m + 1) + X * B ^ (m + 1) - B ^ (m + 2)) := by
      rw [PowerSeries.derivative_pow]
      simp only [Nat.add_sub_cancel]
      rw [show B ^ (m + 1) = B ^ m * B from pow_succ B m,
        show B ^ (m + 2) = B ^ m * B ^ 2 from pow_add B m 2]
      linear_combination (((m + 1 : ℕ) : PowerSeries ℚ) * B ^ m) * hXB
    have hcoeff : coeff (m + 1) ((X : PowerSeries ℚ) * PowerSeries.derivative (B ^ (m + 1))) =
        ((m + 1 : ℕ) : ℚ) * (coeff (m + 1) (B ^ (m + 1)) + coeff m (B ^ (m + 1))
          - coeff (m + 1) (B ^ (m + 2))) := by
      rw [hpow]
      simp only [PowerSeries.coeff_natCast_mul, map_add, map_sub,
        PowerSeries.coeff_succ_X_mul]
    have hleft : coeff (m + 1) ((X : PowerSeries ℚ) * PowerSeries.derivative (B ^ (m + 1))) =
        coeff (m + 1) (B ^ (m + 1)) * ((m : ℚ) + 1) := by
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    rw [hleft] at hcoeff
    push_cast at hcoeff
    have hne : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hEq2 : ((m : ℚ) + 1) * coeff (m + 1) (B ^ (m + 2))
        = ((m : ℚ) + 1) * coeff m (B ^ (m + 1)) := by
      linear_combination hcoeff
    exact mul_left_cancel₀ hne hEq2
  have hA : ∀ m : ℕ, coeff m (B ^ (m + 1)) = 1 := by
    intro m
    induction m with
    | zero => simp [pow_one, hBdef]
    | succ m ih => exact (hrec m).trans ih
  have hEB : E * B = B - X := by linear_combination -hBE
  have hmain : ∀ n j : ℕ, j ≤ n →
      coeff n (E ^ j * B ^ (n + 1)) = if j = 0 then 1 else 0 := by
    intro n
    induction n with
    | zero =>
      intro j hj
      have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      simpa using hA 0
    | succ n ih =>
      have hstep_pow : ∀ j : ℕ, E ^ (j + 1) * B ^ (n + 2)
          = E ^ j * B ^ (n + 2) - X * (E ^ j * B ^ (n + 1)) := by
        intro j
        have eB : B ^ (n + 2) = B ^ (n + 1) * B := by
          rw [show n + 2 = (n + 1) + 1 from rfl, pow_succ]
        calc E ^ (j + 1) * B ^ (n + 2)
            = (E ^ j * B ^ (n + 1)) * (E * B) := by
              rw [pow_succ, eB]
              ring
          _ = (E ^ j * B ^ (n + 1)) * (B - X) := by rw [hEB]
          _ = E ^ j * B ^ (n + 2) - X * (E ^ j * B ^ (n + 1)) := by
              rw [eB]
              ring
      have hstep : ∀ j : ℕ, coeff (n + 1) (E ^ (j + 1) * B ^ (n + 2))
          = coeff (n + 1) (E ^ j * B ^ (n + 2)) - coeff n (E ^ j * B ^ (n + 1)) := by
        intro j
        rw [hstep_pow j]
        simp only [map_sub, PowerSeries.coeff_succ_X_mul]
      have hsucc : ∀ j : ℕ, j ≤ n + 1 →
          coeff (n + 1) (E ^ j * B ^ (n + 2)) = if j = 0 then 1 else 0 := by
        intro j
        induction j with
        | zero =>
          intro _
          simpa using hA (n + 1)
        | succ j ihj =>
          intro hj'
          have ihj' := ihj (by omega)
          have hjlen : j ≤ n := by omega
          rw [hstep j, ihj', ih j hjlen]
          by_cases hj0 : j = 0 <;> simp [hj0]
      intro j hj
      exact hsucc j hj
  exact hmain n j hj

end HodgeAtoms.SchemeGRR
