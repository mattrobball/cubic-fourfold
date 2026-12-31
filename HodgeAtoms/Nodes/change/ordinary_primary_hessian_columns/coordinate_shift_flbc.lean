module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension.api
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api

public section

namespace HodgeAtoms

/-- The parity of a natural number as an element of `ZMod 2` is one exactly for odd
numbers. -/
theorem zmod2_natCast_eq_one_iff_odd (n : ℕ) : (n : ZMod 2) = 1 ↔ Odd n := by
  rw [Nat.odd_iff, ← ZMod.val_eq_one (by norm_num : 1 < 2) (n : ZMod 2), ZMod.val_natCast]

/-- The value of an element of `ZMod 2` is one exactly on the element one. -/
theorem zmod2_val_eq_ite (a : ZMod 2) : a.val = if a = 1 then 1 else 0 := by
  have hlt := ZMod.val_lt a
  by_cases h : a = 1
  · rw [ite_eq_left h, (ZMod.val_eq_one (by norm_num : 1 < 2) a).mpr h]
  · rw [ite_eq_right h]
    have hne : a.val ≠ 1 := fun hv => h ((ZMod.val_eq_one (by norm_num : 1 < 2) a).mp hv)
    omega

/-- The scalar of `coordinateShift` on a parity given by a degree function is the
`fourierLeftBulkCoefficient` multiplier, and the shifted coefficient is read at the
raised index when that index is admissible. -/
theorem coordinateShift_eq_fourierLeftBulkCoefficient
    {R : Type*} [CommRing R]
    {J : Type*} [Fintype J] [LinearOrder J]
    (deg : J → ℕ) (j : J)
    (G : {I : J →₀ ℕ // ∀ t : J, (deg t : ZMod 2) = 1 → I t ≤ 1} → R)
    (I : {I : J →₀ ℕ // ∀ t : J, (deg t : ZMod 2) = 1 → I t ≤ 1})
    (h : ∀ t : J, (deg t : ZMod 2) = 1 → (I.val + Finsupp.single j (1 : ℕ)) t ≤ 1) :
    coordinateShift (fun t => (deg t : ZMod 2)) j G I =
      (fourierLeftBulkCoefficient (fun t => (deg t : ℤ)) j I.val : R) *
        G ⟨I.val + Finsupp.single j (1 : ℕ), h⟩ := by
  classical
  have hpar : ∀ t : J, (deg t : ZMod 2) = 1 ↔ Odd (deg t) := fun t =>
    zmod2_natCast_eq_one_iff_odd (deg t)
  have hval : ∀ t : J, ((deg t : ZMod 2)).val = if Odd (deg t) then 1 else 0 := by
    intro t
    rw [zmod2_val_eq_ite]
    by_cases ht : Odd (deg t)
    · rw [ite_eq_left ht, ite_eq_left ((hpar t).mpr ht)]
    · rw [ite_eq_right ht, ite_eq_right (fun hc => ht ((hpar t).mp hc))]
  rw [coordinateShift_apply]
  dsimp only
  rw [dite_eq_left h]
  have hrep : ¬ ∃ i, Odd (deg i) ∧ 1 < (I.val + Finsupp.single j (1 : ℕ)) i := by
    rintro ⟨i, hi, hlt⟩
    exact absurd (h i ((hpar i).mpr hi)) (not_le.mpr hlt)
  have hnotrep : ¬ ∃ i, Odd ((fun t => (deg t : ℤ)) i) ∧
      1 < I.val i + Finsupp.single j 1 i := by
    rintro ⟨i, hi, hlt⟩
    exact hrep ⟨i, by simpa using hi, by simpa only [Finsupp.add_apply] using hlt⟩
  set s : ℕ := (if Odd ((fun t => (deg t : ℤ)) j) then
    I.val.sum (fun i n => if i < j ∧ Odd ((fun t => (deg t : ℤ)) i) then n else 0) else 0)
    with hsdef
  have hflbc : fourierLeftBulkCoefficient (fun t => (deg t : ℤ)) j I.val =
      (-1 : ℤ) ^ s * (I.val j + 1 : ℤ) := by
    have h := fourierLeftBulkCoefficient_of_not_repeated (fun t => (deg t : ℤ)) j I.val hnotrep
    simpa only [hsdef] using h
  set E : ℕ := ((deg j : ZMod 2)).val *
    (∑ k : J, if k < j then ((deg k : ZMod 2)).val * I.val k else 0) with hEdef
  have hsum : ∀ hj : Odd (deg j),
      (∑ k : J, if k < j then (if Odd (deg k) then 1 else 0) * I.val k else 0) =
      ∑ i ∈ I.val.support, if i < j ∧ Odd (deg i) then I.val i else 0 := by
    intro hj
    rw [← Finset.sum_subset (Finset.subset_univ I.val.support)]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases hkj : k < j <;> by_cases hk : Odd (deg k) <;> simp [hkj, hk]
    · intro k _ hk
      rw [Finsupp.notMem_support_iff] at hk
      simp [hk]
  have hsplit : (∑ k : J, if k < j then ((deg k : ZMod 2)).val * I.val k else 0) =
      ∑ k : J, if k < j then (if Odd (deg k) then 1 else 0) * I.val k else 0 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [hval k]
  have hEs : E = s := by
    rw [hEdef, hval j, hsdef]
    by_cases hj : Odd (deg j)
    · simp only [hj, ite_true, one_mul, Int.odd_natCast]
      rw [hsplit, hsum hj, Finsupp.sum]
    · simp only [hj, ite_false, Int.odd_natCast]
      simp
  have hfin : (-1 : R) ^ E = (((-1 : ℤ) ^ s : ℤ) : R) := by
    rw [hEs]
    push_cast
    rfl
  rw [hfin, hflbc]
  push_cast
  ring

end HodgeAtoms
