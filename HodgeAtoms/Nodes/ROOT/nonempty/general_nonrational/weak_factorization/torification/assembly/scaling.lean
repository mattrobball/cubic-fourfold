module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

/-!
# Scaling values of homogeneous functions into a valuation ring

Let finitely many elements of an algebraically closed field with a valuation ring be given integral
weights. If the products of weight zero lie in the valuation ring and some element of positive
weight is nonzero, then after scaling by a unit all elements lie in the valuation ring, and one of
the elements of positive weight becomes one.
-/

public section

namespace HodgeAtoms

/-- An element of a field with a nonzero power in a valuation ring lies in the valuation ring. -/
theorem mem_valuationSubring_of_pow_mem {F : Type*} [Field F] (O : ValuationSubring F) {x : F}
    {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ O) : x ∈ O := by
  rcases O.mem_or_inv_mem x with hx | hx
  · exact hx
  by_cases h0 : x = 0
  · rw [h0]
    exact O.zero_mem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have h1 : x ^ (m + 1) * x⁻¹ ^ m = x := by
    rw [pow_succ', mul_assoc, ← mul_pow, mul_inv_cancel₀ h0, one_pow, mul_one]
  rw [← h1]
  exact O.mul_mem _ _ h (pow_mem hx m)

/-- Scaling elements of integral weights into a valuation ring of an algebraically closed field. -/
theorem exists_scaling {F ι : Type*} [Field F] [IsAlgClosed F] (O : ValuationSubring F)
    (s : Finset ι) (y : ι → F) (d : ι → ℤ) (hj : ∃ j ∈ s, 0 < d j ∧ y j ≠ 0)
    (H : ∀ i ∈ s, ∀ j ∈ s, d i ≤ 0 → 0 < d j →
      y i ^ (d j).natAbs * y j ^ (d i).natAbs ∈ O) :
    ∃ t : Fˣ, (∀ i ∈ s, ((t ^ d i : Fˣ) : F) * y i ∈ O) ∧
      ∃ j ∈ s, 0 < d j ∧ ((t ^ d j : Fˣ) : F) * y j = 1 := by
  classical
  let S := s.filter fun i => 0 < d i ∧ y i ≠ 0
  have hS : ∀ {i}, i ∈ S ↔ i ∈ s ∧ 0 < d i ∧ y i ≠ 0 := by
    intro i
    exact Finset.mem_filter
  have hSne : S.Nonempty := hj.elim fun j h => ⟨j, hS.mpr h⟩
  let N : ℕ := ∏ i ∈ S, (d i).natAbs
  have hdpos : ∀ i ∈ S, (d i).natAbs ≠ 0 := fun i hi =>
    Int.natAbs_ne_zero.mpr (hS.mp hi).2.1.ne'
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr hdpos
  have hdvd : ∀ i ∈ S, (d i).natAbs * (N / (d i).natAbs) = N := fun i hi =>
    Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ hi)
  obtain ⟨j, hjS, hmax⟩ := S.exists_max_image
    (fun i => O.valuation (y i) ^ (N / (d i).natAbs)) hSne
  obtain ⟨hjs, hjd, hjy⟩ := hS.mp hjS
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (y j)⁻¹ (Nat.pos_of_ne_zero (hdpos j hjS))
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_pow (hdpos j hjS)] at hc
    exact inv_ne_zero hjy hc.symm
  let t : Fˣ := Units.mk0 c hc0
  have hdj : d j = (d j).natAbs := (Int.natAbs_of_nonneg hjd.le).symm
  have ht : t ^ d j = (Units.mk0 (y j) hjy)⁻¹ := by
    apply Units.ext
    rw [hdj, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    exact hc
  refine ⟨t, fun i hi => ?_, j, hjs, hjd, ?_⟩
  · rcases le_or_gt (d i) 0 with hid | hid
    · refine mem_valuationSubring_of_pow_mem O (hdpos j hjS) ?_
      have h1 : (t ^ d i) ^ (d j).natAbs = Units.mk0 (y j) hjy ^ (d i).natAbs := by
        rw [← zpow_natCast, ← hdj, ← zpow_mul, mul_comm, zpow_mul, ht, inv_zpow', ← zpow_natCast]
        congr 1
        lia
      have h2 : (((t ^ d i : Fˣ) : F) * y i) ^ (d j).natAbs =
          y i ^ (d j).natAbs * y j ^ (d i).natAbs := by
        rw [mul_pow, ← Units.val_pow_eq_pow_val, h1, Units.val_pow_eq_pow_val, Units.val_mk0,
          mul_comm]
      rw [h2]
      exact H i hi j hjs hid hjd
    · by_cases hy : y i = 0
      · rw [hy, mul_zero]
        exact O.zero_mem
      have hiS : i ∈ S := hS.mpr ⟨hi, hid, hy⟩
      have ha : N / (d i).natAbs ≠ 0 := fun h => hN (by rw [← hdvd i hiS, h, mul_zero])
      refine mem_valuationSubring_of_pow_mem O ha ?_
      have hdi : d i = (d i).natAbs := (Int.natAbs_of_nonneg hid.le).symm
      have h1 : (t ^ d i) ^ (N / (d i).natAbs) =
          (Units.mk0 (y j) hjy)⁻¹ ^ (N / (d j).natAbs) := by
        have h2 : t ^ d i = t ^ (d i).natAbs := (congrArg (t ^ ·) hdi).trans (zpow_natCast _ _)
        have h3 : t ^ d j = t ^ (d j).natAbs := (congrArg (t ^ ·) hdj).trans (zpow_natCast _ _)
        rw [← ht, h2, h3, ← pow_mul, ← pow_mul, hdvd i hiS, hdvd j hjS]
      rw [mul_pow, ← Units.val_pow_eq_pow_val, h1, ← O.valuation_le_one_iff,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mk0, map_mul, map_pow,
        map_pow, map_inv₀]
      have hpos : 0 < O.valuation (y j) ^ (N / (d j).natAbs) :=
        pow_pos (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hjy)) _
      rw [inv_pow, inv_mul_le_iff₀ hpos, mul_one]
      exact hmax i hiS
  · rw [ht, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel₀ hjy]

end HodgeAtoms
