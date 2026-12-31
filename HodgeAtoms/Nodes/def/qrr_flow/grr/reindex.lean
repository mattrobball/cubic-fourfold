module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat

public section

open scoped BigOperators

namespace HodgeAtoms

/-- Reindex the truncated double sum by the total shifted power `t = l + j - 1`. -/
theorem qrrFlowGRRReindex (p D : ℕ) (f : ℕ → ℕ → ℂ)
    (h : ∀ j l, (l + j - 1 = 0 ∨ p < l + j - 1) → f j l = 0) :
    (∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1), f j l) =
    ∑ t ∈ Finset.Icc 1 p, ∑ j : Fin (t + 2),
      if t + 1 - j.val ≤ D then f j.val (t + 1 - j.val) else 0 := by
  -- Step 1: expand the right-hand inner sum over `Fin (t + 2)` to a range sum.
  have hR : (∑ t ∈ Finset.Icc 1 p, ∑ j : Fin (t + 2),
        if t + 1 - j.val ≤ D then f j.val (t + 1 - j.val) else 0)
      = ∑ t ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (t + 2),
          if t + 1 - j ≤ D then f j (t + 1 - j) else 0 := by
    apply Finset.sum_congr rfl
    intro t _
    exact Fin.sum_univ_eq_sum_range
      (fun j => if t + 1 - j ≤ D then f j (t + 1 - j) else 0) (t + 2)
  rw [hR]
  -- Step 2: insert the sum over `t ∈ Icc 1 p` of the indicator of `l + j - 1 = t`.
  have hL : (∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1), f j l)
      = ∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1),
          ∑ t ∈ Finset.Icc 1 p, if l + j - 1 = t then f j l else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_ite_eq]
    by_cases ht : l + j - 1 ∈ Finset.Icc 1 p
    · rw [ite_eq_left ht]
    · rw [ite_eq_right ht]
      exact h j l (by
        rw [Finset.mem_Icc] at ht
        omega)
  rw [hL]
  -- Step 3: commute the sums to put `t` first.
  have hC : (∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1),
        ∑ t ∈ Finset.Icc 1 p, if l + j - 1 = t then f j l else 0)
      = ∑ t ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (p + 2),
          ∑ l ∈ Finset.range (D + 1), if l + j - 1 = t then f j l else 0 := by
    calc
      (∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1),
          ∑ t ∈ Finset.Icc 1 p, if l + j - 1 = t then f j l else 0)
          = ∑ j ∈ Finset.range (p + 2), ∑ t ∈ Finset.Icc 1 p,
              ∑ l ∈ Finset.range (D + 1), if l + j - 1 = t then f j l else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            rw [Finset.sum_comm]
      _ = ∑ t ∈ Finset.Icc 1 p, ∑ j ∈ Finset.range (p + 2),
              ∑ l ∈ Finset.range (D + 1), if l + j - 1 = t then f j l else 0 := by
            rw [Finset.sum_comm]
  rw [hC]
  -- Step 4: compare the inner sums for each `t ∈ Icc 1 p`.
  apply Finset.sum_congr rfl
  intro t ht
  rw [Finset.mem_Icc] at ht
  obtain ⟨ht1, htp⟩ := ht
  -- Restrict the sum over `j ∈ range (p + 2)` to `j ∈ range (t + 2)`.
  have hrestrict : (∑ j ∈ Finset.range (p + 2), ∑ l ∈ Finset.range (D + 1),
        if l + j - 1 = t then f j l else 0)
      = ∑ j ∈ Finset.range (t + 2), ∑ l ∈ Finset.range (D + 1),
          if l + j - 1 = t then f j l else 0 := by
    symm
    apply Finset.sum_subset
    · intro j hj
      rw [Finset.mem_range] at hj ⊢
      omega
    · intro j hj hjnot
      rw [Finset.mem_range] at hj hjnot
      apply Finset.sum_eq_zero
      intro l _
      have hne : ¬ (l + j - 1 = t) := by omega
      rw [ite_eq_right hne]
  rw [hrestrict]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  -- Collapse the sum over `l` to the single solution `l = t + 1 - j`.
  have hsum : (∑ l ∈ Finset.range (D + 1),
        if l + j - 1 = t then f j l else 0)
      = if t + 1 - j ≤ D then f j (t + 1 - j) else 0 := by
    have hiff : ∀ l, (if l + j - 1 = t then f j l else 0)
        = (if l = t + 1 - j then f j l else 0) := by
      intro l
      have hlt : l + j - 1 = t ↔ l = t + 1 - j := by omega
      by_cases hl : l + j - 1 = t
      · rw [ite_eq_left hl, ite_eq_left (hlt.mp hl)]
      · have hl2 : l ≠ t + 1 - j := fun hh => hl (hlt.mpr hh)
        rw [ite_eq_right hl, ite_eq_right hl2]
    calc
      (∑ l ∈ Finset.range (D + 1),
          if l + j - 1 = t then f j l else 0)
          = ∑ l ∈ Finset.range (D + 1),
              if l = t + 1 - j then f j l else 0 :=
            Finset.sum_congr rfl (fun l _ => hiff l)
      _ = if t + 1 - j ∈ Finset.range (D + 1) then f j (t + 1 - j) else 0 :=
            Finset.sum_ite_eq' (Finset.range (D + 1)) (t + 1 - j) (fun l => f j l)
      _ = if t + 1 - j ≤ D then f j (t + 1 - j) else 0 := by
            by_cases hle : t + 1 - j ≤ D
            · rw [ite_eq_left hle, ite_eq_left (by rw [Finset.mem_range]; omega)]
            · rw [ite_eq_right hle, ite_eq_right (by rw [Finset.mem_range]; omega)]
  exact hsum

end HodgeAtoms
