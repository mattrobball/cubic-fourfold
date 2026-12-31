module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.trunc_exp

public noncomputable section

namespace HodgeAtoms

theorem coeff_truncExpNeg_ramified_pole {A : Type*} [Ring A] [Algebra ℂ A]
    (T : PowerSeries A) (h0 : PowerSeries.coeff 0 T = 0)
    (raw : LaurentSeries A) (p : ℕ) (hp : ∀ k < -(p : ℤ), raw.coeff k = 0)
    (c : ℂ) (s : ℤ) (hs : 0 < s) (d : ℤ) :
    let E : PowerSeries A := PowerSeries.mk fun k => ∑ a ∈ Finset.range (k + 1),
      (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a)
    let scaled : PowerSeries A := PowerSeries.mk fun k => c • raw.coeff ((k : ℤ) - p)
    let normalized : PowerSeries A := PowerSeries.mk fun k =>
      ∑ a ∈ Finset.range (k + 1), (a.factorial : ℂ)⁻¹ • PowerSeries.coeff k ((-T) ^ a * scaled)
    let offset := d + s * p
    (if s ∣ d then c • (HahnSeries.ofPowerSeries ℤ A E * raw).coeff (d / s) else 0) =
      if 0 ≤ offset ∧ s ∣ offset then PowerSeries.coeff (offset / s).toNat normalized else 0 := by
  intro E scaled normalized offset
  have hneg (u : PowerSeries A) (m : ℤ) (hm : m < 0) :
      (HahnSeries.ofPowerSeries ℤ A u).coeff m = 0 := by
    rw [HahnSeries.ofPowerSeries_apply]
    refine HahnSeries.embDomain_notin_image_support ?_
    rintro ⟨i, _, hi⟩
    change (i : ℤ) = m at hi
    omega
  have hpos (u : PowerSeries A) (m : ℤ) (hm : 0 ≤ m) :
      (HahnSeries.ofPowerSeries ℤ A u).coeff m = PowerSeries.coeff m.toNat u := by
    exact (congrArg (HahnSeries.ofPowerSeries ℤ A u).coeff (Int.toNat_of_nonneg hm).symm).trans
      (HahnSeries.ofPowerSeries_apply_coeff _ _)
  let L : LaurentSeries A := HahnSeries.single (-(p : ℤ)) 1
  have hraw : c • raw = L * HahnSeries.ofPowerSeries ℤ A scaled := by
    apply HahnSeries.ext
    funext i
    unfold L
    rw [HahnSeries.coeff_smul, HahnSeries.coeff_single_mul, one_mul]
    by_cases hi : i < -(p : ℤ)
    · rw [hp i hi, smul_zero, hneg _ _ (by omega)]
    · rw [hpos _ _ (by omega)]
      simp only [scaled, PowerSeries.coeff_mk, show ((i - -(p : ℤ)).toNat : ℤ) - p = i by omega]
  have hcomm : HahnSeries.ofPowerSeries ℤ A E * L = L * HahnSeries.ofPowerSeries ℤ A E := by
    apply HahnSeries.ext
    funext i
    unfold L
    rw [HahnSeries.coeff_mul_single, HahnSeries.coeff_single_mul, mul_one, one_mul]
  by_cases hd : s ∣ d
  · have ho : offset = s * (d / s + p) := by
      rw [mul_add, Int.mul_ediv_cancel' hd]
    rw [ite_eq_left hd, ho,
      Int.mul_ediv_cancel_left _ hs.ne', ← HahnSeries.coeff_smul, ← mul_smul_comm,
      hraw, ← mul_assoc, hcomm, mul_assoc, ← map_mul]
    unfold L
    rw [HahnSeries.coeff_single_mul, one_mul, sub_neg_eq_add]
    by_cases h : 0 ≤ d / s + (p : ℤ)
    · rw [hpos _ _ h, ite_eq_left ⟨mul_nonneg hs.le h, dvd_mul_right _ _⟩]
      unfold normalized
      rw [PowerSeries.coeff_mk]
      exact coeff_truncExpNeg_mul T h0 scaled _
    · rw [ite_eq_right (fun h' => h ((mul_nonneg_iff_of_pos_left hs).mp h'.1))]
      exact hneg _ _ (lt_of_not_ge h)
  · rw [ite_eq_right hd, ite_eq_right]
    intro h
    apply hd
    simpa only [offset, add_sub_cancel_right] using dvd_sub h.2 (dvd_mul_right s (p : ℤ))

end HodgeAtoms
