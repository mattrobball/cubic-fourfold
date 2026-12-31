module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- The polynomial `(z - λ) ^ r + ∑ cᵢ (z - λ) ^ (r - 1 - i)`, as a Laurent series in `1 / λ`, is
`λ ^ r` times a power series in `1 / λ` with constant coefficient `(-1) ^ r`. -/
@[blueprint "center_denominator_leading"]
theorem centerDenominator_leading {R : Type*} [CommRing R] (r : ℕ) (z : R) (ch : Fin r → R) :
    ∃ P : PowerSeries R, PowerSeries.constantCoeff P = (-1) ^ r ∧
      (HahnSeries.C z - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (ch i) *
        (HahnSeries.C z - HahnSeries.single (-1) 1) ^ (r - 1 - i.val) =
          (HahnSeries.single (-(r : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R P : LaurentSeries R) := by
  let y : PowerSeries R := PowerSeries.C z * PowerSeries.X - 1
  have hy : (HahnSeries.C z - HahnSeries.single (-1) 1 : LaurentSeries R) =
      HahnSeries.single (-1) 1 * HahnSeries.ofPowerSeries ℤ R y := by
    have hy1 : HahnSeries.ofPowerSeries ℤ R y = HahnSeries.C z * HahnSeries.single 1 1 - 1 := by
      rw [map_sub, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X]
      exact congrArg _ (map_one (HahnSeries.ofPowerSeries ℤ R))
    rw [hy1, mul_sub, mul_one, mul_left_comm, HahnSeries.single_mul_single, one_mul, neg_add_cancel]
    exact congrArg (· - _) (mul_one _).symm
  have hpow (k : ℕ) : (HahnSeries.C z - HahnSeries.single (-1) 1 : LaurentSeries R) ^ k =
      HahnSeries.single (-(k : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ R (y ^ k) := by
    rw [hy, mul_pow, HahnSeries.single_pow, one_pow, map_pow, nsmul_eq_mul, mul_neg_one]
  refine ⟨y ^ r + ∑ i : Fin r, PowerSeries.C (ch i) * PowerSeries.X ^ (i.val + 1) *
    y ^ (r - 1 - i.val), ?_, ?_⟩
  · have hy0 : PowerSeries.constantCoeff y = -1 := by simp [y]
    rw [map_add, map_pow, hy0, map_sum, Finset.sum_eq_zero, add_zero]
    intro i _
    rw [map_mul, map_mul, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.succ_ne_zero _),
      mul_zero, zero_mul]
  · rw [map_add, mul_add, ← hpow, map_sum, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [hpow, map_mul, map_mul, HahnSeries.ofPowerSeries_C, HahnSeries.ofPowerSeries_X_pow]
    have h : (HahnSeries.single (-((r - 1 - i.val : ℕ) : ℤ)) (1 : R)) =
        HahnSeries.single (-(r : ℤ)) 1 * HahnSeries.single ((i.val + 1 : ℕ) : ℤ) 1 := by
      rw [HahnSeries.single_mul_single, one_mul]
      refine congrArg (fun k : ℤ => HahnSeries.single k (1 : R)) ?_
      have := i.isLt
      omega
    rw [h]
    ring

/-- The series `μ = λ / ((z - λ) ^ r + ∑ cᵢ (z - λ) ^ (r - 1 - i))` in `1 / λ` exists and has order
at least `r - 1`, and dividing by the denominator is multiplication by `μ / λ`. -/
@[blueprint "exists_center_denominator_inverse"]
theorem exists_centerDenominator_inverse {R : Type*} [CommRing R] (r : ℕ) (z : R) (ch : Fin r → R) :
    ∃ μ : LaurentSeries R, (∀ k < (r : ℤ) - 1, μ.coeff k = 0) ∧
      μ * ((HahnSeries.C z - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (ch i) *
        (HahnSeries.C z - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) = HahnSeries.single (-1) 1 ∧
      ∀ f h : LaurentSeries R,
        ((HahnSeries.C z - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (ch i) *
          (HahnSeries.C z - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) * h =
            HahnSeries.single (-1) 1 * f → h = μ * f := by
  obtain ⟨P, hP0, hP⟩ := centerDenominator_leading r z ch
  have hPu : IsUnit P := PowerSeries.isUnit_iff_constantCoeff.mpr
    (hP0 ▸ (isUnit_one.neg.pow r))
  obtain ⟨Q, hQ⟩ := hPu.exists_left_inv
  have hden : (HahnSeries.single ((r : ℤ) - 1) 1 * HahnSeries.ofPowerSeries ℤ R Q) *
      ((HahnSeries.C z - HahnSeries.single (-1) 1) ^ r + ∑ i : Fin r, HahnSeries.C (ch i) *
        (HahnSeries.C z - HahnSeries.single (-1) 1) ^ (r - 1 - i.val)) =
          HahnSeries.single (-1) 1 := by
    rw [hP, mul_mul_mul_comm, ← map_mul, hQ, map_one (HahnSeries.ofPowerSeries ℤ R), mul_one, HahnSeries.single_mul_single,
      one_mul, show (r : ℤ) - 1 + -(r : ℤ) = -1 by ring]
  refine ⟨HahnSeries.single ((r : ℤ) - 1) 1 * HahnSeries.ofPowerSeries ℤ R Q, fun k hk => ?_, hden,
    fun f h hh => ?_⟩
  · rw [HahnSeries.coeff_single_mul]
    refine (congrArg (1 * ·) (PowerSeries.coeff_coe (R := R) Q (k - ((r : ℤ) - 1)))).trans ?_
    rw [ite_eq_left (by omega), mul_zero]
  · have h1 : HahnSeries.single 1 (1 : R) * HahnSeries.single (-1) 1 = 1 := by
      rw [HahnSeries.single_mul_single, one_mul, add_neg_cancel]
      rfl
    have h2 := congrArg (fun t => HahnSeries.single 1 (1 : R) *
      ((HahnSeries.single ((r : ℤ) - 1) 1 * HahnSeries.ofPowerSeries ℤ R Q) * t)) hh
    beta_reduce at h2
    rw [← mul_assoc (HahnSeries.single ((r : ℤ) - 1) 1 * HahnSeries.ofPowerSeries ℤ R Q) _ h, hden,
      ← mul_assoc, h1, one_mul, mul_left_comm _ (HahnSeries.single (-1) 1) f, ← mul_assoc, h1,
      one_mul] at h2
    exact h2

end HodgeAtoms
