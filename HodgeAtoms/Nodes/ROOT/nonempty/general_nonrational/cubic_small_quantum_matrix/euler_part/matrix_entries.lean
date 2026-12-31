module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace HodgeAtoms

/-- A linear functional applied to an entry of three times the explicit `5 × 5` cubic matrix. -/
theorem cubicEulerMatrix_entry_coeff {C : Type*} [Ring C] [Algebra ℂ C] (co : C →ₗ[ℂ] ℂ)
    (q : C) (a b : ℂ) (l j : Fin 5) :
    co ((3 • Matrix.of ![![0, 0, a • q, 0, 0], ![1, 0, 0, b • q, 0],
        ![0, 1, 0, 0, a • q], ![0, 0, 1, 0, 0], ![0, 0, 0, 1, 0]]) l j) =
      3 * ((if l.val = j.val + 1 then co 1 else 0) +
        (if (l.val = 0 ∧ j.val = 2) ∨ (l.val = 2 ∧ j.val = 4) then a * co q
          else if l.val = 1 ∧ j.val = 3 then b * co q else 0)) := by
  have hsm : ∀ M : Matrix (Fin 5) (Fin 5) C, co ((3 • M) l j) = 3 * co (M l j) := fun M => by
    change co (3 • M l j) = _
    rw [map_nsmul, nsmul_eq_mul]
    norm_num
  rw [hsm]
  congr 1
  fin_cases l <;> fin_cases j <;> simp

/-- The value of each entry at a curve class of degree `d`: the entry vanishes unless
`3 d = j + 1 - l`, and the degree `0` and degree `1` cases are read off from the classical and the
line correlators. -/
theorem cubicEulerMatrix_entry_values (Cv : Fin 5 → Fin 5 → ℂ) (a b o w : ℂ) (d : ℕ)
    (hw : ∀ l j : Fin 5, Cv j (Fin.rev l) ≠ 0 → (3 : ℤ) * d = (j.val : ℤ) + 1 - l.val)
    (h0 : d = 0 → o = 1 ∧ w = 0 ∧ ∀ j k : Fin 5, Cv j k = if j.val + k.val = 3 then 3 else 0)
    (h1 : d = 1 → o = 0 ∧ w = 1 ∧ Cv 2 4 = 3 * a ∧ Cv 3 3 = 3 * b ∧ Cv 4 2 = 3 * a)
    (h2 : 2 ≤ d → o = 0 ∧ w = 0) (l j : Fin 5) :
    Cv j (Fin.rev l) =
      3 * ((if l.val = j.val + 1 then o else 0) +
        (if (l.val = 0 ∧ j.val = 2) ∨ (l.val = 2 ∧ j.val = 4) then a * w
          else if l.val = 1 ∧ j.val = 3 then b * w else 0)) := by
  have hz : ∀ l j : Fin 5, (3 : ℤ) * d ≠ (j.val : ℤ) + 1 - l.val → Cv j (Fin.rev l) = 0 :=
    fun l j hne => by
      by_contra h
      exact hne (hw l j h)
  rcases Nat.lt_or_ge d 2 with hd | hd
  · obtain rfl | rfl : d = 0 ∨ d = 1 := by omega
    · obtain ⟨ho, hw0, hC⟩ := h0 rfl
      subst ho hw0
      rw [hC, Fin.val_rev]
      simp only [mul_zero, ite_self, add_zero]
      by_cases h : l.val = j.val + 1
      · have hsum : j.val + (5 - (l.val + 1)) = 3 := by omega
        rw [if_pos hsum, if_pos h, mul_one]
      · have hsum : ¬ j.val + (5 - (l.val + 1)) = 3 := by omega
        rw [if_neg hsum, if_neg h, mul_zero]
    · obtain ⟨ho, hw1, h24, h33, h42⟩ := h1 rfl
      subst ho hw1
      simp only [ite_self, zero_add, mul_one]
      by_cases h02 : l.val = 0 ∧ j.val = 2
      · have hl : l = 0 := Fin.ext h02.1
        have hj : j = 2 := Fin.ext h02.2
        subst hl hj
        rw [show Fin.rev (0 : Fin 5) = 4 from rfl, h24]
        simp
      by_cases h24' : l.val = 2 ∧ j.val = 4
      · have hl : l = 2 := Fin.ext h24'.1
        have hj : j = 4 := Fin.ext h24'.2
        subst hl hj
        rw [show Fin.rev (2 : Fin 5) = 2 from rfl, h42]
        simp
      by_cases h13 : l.val = 1 ∧ j.val = 3
      · have hl : l = 1 := Fin.ext h13.1
        have hj : j = 3 := Fin.ext h13.2
        subst hl hj
        rw [show Fin.rev (1 : Fin 5) = 3 from rfl, h33]
        simp
      · have hne : (3 : ℤ) * (1 : ℕ) ≠ (j.val : ℤ) + 1 - l.val := by
          have := l.isLt
          have := j.isLt
          omega
        rw [hz l j hne, if_neg (by tauto), if_neg h13, mul_zero]
  · obtain ⟨ho, hw2⟩ := h2 hd
    subst ho hw2
    have hne : (3 : ℤ) * d ≠ (j.val : ℤ) + 1 - l.val := by
      have := l.isLt
      have := j.isLt
      omega
    rw [hz l j hne]
    simp

end HodgeAtoms
