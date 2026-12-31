module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.bulk_series_ring.finite_super_power_series.coordinate_derivations.graded_completion_extension.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.coordinate_shift_flbc
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.insert
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_word_series

public section

namespace HodgeAtoms

/-- Two left derivatives put the outer letter first and the inner letter last.
Only the sign for moving the outer letter past the bulk coordinates remains. -/
theorem coordinateShift_twice_descendantBulkCoefficient
    {J : Type*} [Fintype J] [LinearOrder J] (deg : J → ℕ)
    (C : List J → ℚ) (a b : J)
    (m : {v : J →₀ ℕ // ∀ t, (deg t : ZMod 2) = 1 → v t ≤ 1}) :
    let odd := fun j => decide (deg j % 2 = 1)
    let parity := fun j => (deg j : ZMod 2)
    (∀ (l : List J) (x y : J) (r : List J),
      C (l ++ x :: y :: r) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          C (l ++ y :: x :: r)) →
    coordinateShift parity a (coordinateShift parity b
        (fun v => descendantBulkCoefficient odd v.val C)) m =
      ((-1 : ℚ) ^ (if odd a then m.val.toMultiset.countP (fun j => odd j = true) else 0)) •
        descendantBulkCoefficient odd m.val (fun w => C (a :: (w ++ [b]))) := by
  classical
  intro odd parity hsym
  have cast_eq (j : J) (u : J →₀ ℕ) :
      fourierLeftBulkCoefficient (fun t => (deg t : ℤ)) j u =
      fourierLeftBulkCoefficient (fun t => if odd t then (1 : ℤ) else 0) j u := by
    have ho (t : J) : Odd ((deg t : ℤ)) ↔ Odd (if odd t then (1 : ℤ) else 0) := by
      by_cases ht : deg t % 2 = 1 <;> simp [odd, ht, Int.odd_natCast, Nat.odd_iff]
    have hhex : (∃ i, Odd ((deg i : ℤ)) ∧ 1 < u i + Finsupp.single j 1 i) ↔
        (∃ i, Odd ((if odd i then (1 : ℤ) else 0)) ∧
          1 < u i + Finsupp.single j 1 i) := by
      constructor
      · intro ⟨i, hi, hlt⟩
        exact ⟨i, (ho i).mp hi, hlt⟩
      · intro ⟨i, hi, hlt⟩
        exact ⟨i, (ho i).mpr hi, hlt⟩
    rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def, hhex]
    by_cases h1 : ∃ i, Odd ((if odd i then (1 : ℤ) else 0)) ∧
        1 < u i + Finsupp.single j 1 i
    · rw [ite_eq_left h1, ite_eq_left h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      congr 1
      by_cases hj : Odd ((if odd j then (1 : ℤ) else 0))
      · rw [ite_eq_left ((ho j).mpr hj), ite_eq_left hj]
        have hsum : u.sum (fun q n => if q < j ∧ Odd ((deg q : ℤ)) then n else 0) =
            u.sum (fun q n => if q < j ∧ Odd
              ((if odd q then (1 : ℤ) else 0)) then n else 0) := by
          apply Finsupp.sum_congr
          intro q n
          by_cases hqj : q < j
          · by_cases hq : Odd ((if odd q then (1 : ℤ) else 0))
            · rw [ite_eq_left ⟨hqj, (ho q).mpr hq⟩, ite_eq_left ⟨hqj, hq⟩]
            · have h1 : ¬ (q < j ∧ Odd ((deg q : ℤ))) := fun h2 => hq ((ho q).mp h2.2)
              rw [ite_eq_right h1, ite_eq_right (fun h => hq h.2)]
          · rw [ite_eq_right (fun h => hqj h.1), ite_eq_right (fun h => hqj h.1)]
        rw [hsum]
      · rw [ite_eq_right (fun h => hj ((ho j).mp h)), ite_eq_right hj]
  have shift (j : J) (E : List J → ℚ)
      (u : {v : J →₀ ℕ // ∀ t, parity t = 1 → v t ≤ 1}) :
      coordinateShift parity j (fun v => descendantBulkCoefficient odd v.val E) u =
        (fourierLeftBulkCoefficient (fun t => if odd t then (1 : ℤ) else 0) j u.val : ℚ) •
          descendantBulkCoefficient odd (u.val + Finsupp.single j 1) E := by
    rw [← cast_eq]
    by_cases h : ∀ t, parity t = 1 → (u.val + Finsupp.single j (1 : ℕ)) t ≤ 1
    · exact (coordinateShift_eq_fourierLeftBulkCoefficient deg j
        (fun v => descendantBulkCoefficient odd v.val E) u h).trans (smul_eq_mul _ _).symm
    · rw [coordinateShift_apply]
      dsimp only
      rw [dite_eq_right h, fourierLeftBulkCoefficient_eq_zero_of_repeated_odd, Int.cast_zero, zero_smul]
      push Not at h
      obtain ⟨t, ht, ht'⟩ := h
      exact ⟨t, (Int.odd_natCast _).mpr ((zmod2_natCast_eq_one_iff_odd _).mp ht),
        by simpa only [Finsupp.add_apply] using ht'⟩
  have inner : coordinateShift parity b (fun v => descendantBulkCoefficient odd v.val C) =
      fun v => descendantBulkCoefficient odd v.val (fun w => C (w ++ [b])) := by
    funext v
    exact (shift b C v).trans (QRR.fourierLeft_descendantBulkCoefficient_snoc odd C hsym b v.val)
  rw [inner, shift]
  apply fourierLeft_insert_descendantBulkCoefficient
  intro l x y r
  simpa only [List.append_assoc, List.cons_append] using hsym l x y (r ++ [b])

end HodgeAtoms
