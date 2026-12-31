module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Equiv.Basic

public section

namespace HodgeAtoms

/-- The inversion sum for the transposition of the first two elements of `Fin (n + 2)`:
the only contributing pair is `(0, 1)`, so the sum is `1` exactly when the weights at
`0` and `1` are both odd. -/
@[blueprint "swap_first_two_inversion_sum"]
theorem swapFirstTwoInversionSum (n : ℕ) (w : Fin (n + 2) → ℤ) :
    (∑ a : Fin (n + 2), ∑ b : Fin (n + 2),
      if a < b ∧ Odd (w (Equiv.swap 0 1 a)) ∧ Odd (w (Equiv.swap 0 1 b)) ∧
          Equiv.swap 0 1 b < Equiv.swap 0 1 a then 1 else 0) =
      if Odd (w 0) ∧ Odd (w 1) then 1 else 0 := by
  have hσval : ∀ x : Fin (n + 2),
      ((Equiv.swap (0 : Fin (n + 2)) 1) x).val =
        if x.val = 0 then 1 else if x.val = 1 then 0 else x.val := by
    intro x
    by_cases h0 : x = 0
    · subst h0
      simp
    by_cases h1 : x = 1
    · subst h1
      simp
    · rw [Equiv.swap_apply_of_ne_of_ne h0 h1]
      have hv0 : x.val ≠ 0 := by
        intro hv
        apply h0
        apply Fin.ext
        simp [hv]
      have hv1 : x.val ≠ 1 := by
        intro hv
        apply h1
        apply Fin.ext
        simp [hv]
      simp [hv0, hv1]
  have hkey : ∀ {a b : Fin (n + 2)}, a < b →
      Equiv.swap (0 : Fin (n + 2)) 1 b < Equiv.swap 0 1 a → a = 0 ∧ b = 1 := by
    intro a b hab hlt
    have habv : a.val < b.val := hab
    have hltv : ((Equiv.swap (0 : Fin (n + 2)) 1) b).val <
        ((Equiv.swap (0 : Fin (n + 2)) 1) a).val := hlt
    rw [hσval a, hσval b] at hltv
    have h01 : a.val = 0 ∧ b.val = 1 := by
      split_ifs at hltv <;> omega
    obtain ⟨ha, hb⟩ := h01
    constructor
    · apply Fin.ext
      simp [ha]
    · apply Fin.ext
      simp [hb]
  have hzero : ∀ {a b : Fin (n + 2)}, ¬ (a = 0 ∧ b = 1) →
      (if a < b ∧ Odd (w (Equiv.swap 0 1 a)) ∧ Odd (w (Equiv.swap 0 1 b)) ∧
          Equiv.swap 0 1 b < Equiv.swap 0 1 a then (1 : ℕ) else 0) = 0 := by
    intro a b hab
    have hnot : ¬ (a < b ∧ Odd (w (Equiv.swap 0 1 a)) ∧ Odd (w (Equiv.swap 0 1 b)) ∧
        Equiv.swap 0 1 b < Equiv.swap 0 1 a) := by
      rintro ⟨hablt, -, -, hlt⟩
      exact hab (hkey hablt hlt)
    simp [hnot]
  rw [Finset.sum_eq_single_of_mem (0 : Fin (n + 2)) (Finset.mem_univ _)
    (fun a _ ha0 => Finset.sum_eq_zero fun b _ => hzero (fun h => ha0 h.1))]
  rw [Finset.sum_eq_single_of_mem (1 : Fin (n + 2)) (Finset.mem_univ _)
    (fun b _ hb1 => hzero (fun h => hb1 h.2))]
  by_cases hodd : Odd (w 0) ∧ Odd (w 1)
  · have hcond : (0 : Fin (n + 2)) < 1 ∧ Odd (w (Equiv.swap 0 1 0)) ∧
        Odd (w (Equiv.swap 0 1 1)) ∧ Equiv.swap 0 1 1 < Equiv.swap 0 1 0 := by
      simp [hodd.1, hodd.2]
    simp [hcond, hodd]
  · simp [hodd]
    intro hw1
    rw [← Int.not_odd_iff_even]
    intro ho0
    exact hodd ⟨ho0, hw1⟩

end HodgeAtoms
