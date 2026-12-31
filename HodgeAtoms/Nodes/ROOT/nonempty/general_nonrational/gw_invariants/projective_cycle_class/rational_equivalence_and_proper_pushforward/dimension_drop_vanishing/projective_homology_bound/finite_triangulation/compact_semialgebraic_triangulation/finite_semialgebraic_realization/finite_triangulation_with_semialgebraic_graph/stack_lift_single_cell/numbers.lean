module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.Convex.OpenSimplex

public section

open Set Topology Filter
open scoped Topology

namespace HodgeAtoms

theorem stackLiftPLNum :
    ∀ (a1 a2 a3 a4 f1 f2 f3 f4 t : ℝ),
      a1 ≤ a3 → a3 ≤ a2 → t ∈ Set.Icc a1 a2 → t ∈ Set.Icc a3 a4 →
      (a3 = a1 ∨ a3 = a2) → (a3 = a2 ∨ a4 = a3 ∨ a4 = a2) →
      (a1 = a3 → f1 = f3) → (a2 = a3 → f2 = f3) → (a2 = a4 → f2 = f4) →
      (a1 = a2 → f1 = f2) → (a3 = a4 → f3 = f4) →
      (if a1 = a2 then f1 else f1 + (t - a1) / (a2 - a1) * (f2 - f1)) =
        (if a3 = a4 then f3 else f3 + (t - a3) / (a4 - a3) * (f4 - f3)) := by
  intro a1 a2 a3 a4 f1 f2 f3 f4 t h13 h32 ht1 ht2 h31 h42 hf13 hf23 hf24 hf12 hf34
  obtain ⟨ht11, ht12⟩ := ht1
  obtain ⟨ht21, ht22⟩ := ht2
  by_cases h21 : a2 = a1
  · have ht1' : t = a1 := le_antisymm (h21 ▸ ht12) ht11
    have h13eq : a1 = a3 := le_antisymm h13 (ht1' ▸ ht21)
    rw [if_pos h21.symm]
    by_cases h34 : a3 = a4
    · rw [if_pos h34]
      exact hf13 h13eq
    · rw [if_neg h34]
      have ht3' : t = a3 := ht1'.trans h13eq
      rw [show t - a3 = 0 from sub_eq_zero.mpr ht3', zero_div, zero_mul, add_zero]
      exact hf13 h13eq
  · by_cases h32eq : a3 = a2
    · have ht2' : t = a3 := le_antisymm (h32eq.symm ▸ ht12) ht21
      have ht_eq : t = a2 := ht2'.trans h32eq
      rw [if_neg (Ne.symm h21)]
      by_cases h34 : a3 = a4
      · rw [if_pos h34, ht_eq, div_self (sub_ne_zero.mpr h21)]
        have e2 := hf23 h32eq.symm
        linarith
      · rw [if_neg h34, show t - a3 = 0 from sub_eq_zero.mpr ht2', ht_eq,
          div_self (sub_ne_zero.mpr h21), zero_div, zero_mul, add_zero]
        have e2 := hf23 h32eq.symm
        linarith
    · have h31eq : a3 = a1 := by
        rcases h31 with h | h
        · exact h
        · exact absurd h h32eq
      by_cases h34 : a3 = a4
      · have ht3' : t = a3 := le_antisymm (h34.symm ▸ ht22) ht21
        have ht1' : t = a1 := ht3'.trans h31eq
        rw [if_pos h34, if_neg (Ne.symm h21),
          show t - a1 = 0 from sub_eq_zero.mpr ht1', zero_div, zero_mul, add_zero]
        exact hf13 h31eq.symm
      · have h42eq : a4 = a2 := by
          rcases h42 with h | h | h
          · exact absurd h h32eq
          · exact absurd h.symm h34
          · exact h
        rw [if_neg h34, if_neg (Ne.symm h21), h31eq, h42eq,
          show f3 = f1 from (hf13 h31eq.symm).symm,
          show f4 = f2 from (hf24 h42eq.symm).symm]

end HodgeAtoms
