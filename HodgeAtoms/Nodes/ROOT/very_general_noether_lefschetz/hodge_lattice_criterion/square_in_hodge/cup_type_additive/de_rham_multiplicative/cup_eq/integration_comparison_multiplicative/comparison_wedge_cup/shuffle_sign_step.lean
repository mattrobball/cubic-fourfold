module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

public section

namespace HodgeAtoms

/-- One step of a simplex shuffle: with `W q b = (-1 : ℤ) ^ ((∑ i, b i) + q * (q + 1) / 2)`,
the weight is unchanged on an initial horizontal step (`d = 0`) and multiplies by
`(-1) ^ p` on a vertical step (`d = 1`). -/
theorem shufflePath_sign_step {p q n : ℕ} (h : p + q = n)
    (b : Fin (n + 1) → ℕ) (c : Fin (n + 2) → ℕ) (hc0 : c 0 = 0)
    (d : ℕ) (hd : d ≤ 1) (hc : ∀ i, c i.succ = b i + d) :
    (-1 : ℤ) ^ ((∑ i, c i) + (q + d) * (q + d + 1) / 2) =
      (-1 : ℤ) ^ (p * d) * (-1 : ℤ) ^ ((∑ i, b i) + q * (q + 1) / 2) := by
  have hsum : (∑ i, c i) = (∑ i, b i) + (n + 1) * d := by
    rw [Fin.sum_univ_succ, hc0, zero_add]
    have hsucc : (∑ i : Fin (n + 1), c i.succ) = ∑ i : Fin (n + 1), (b i + d) :=
      Finset.sum_congr rfl fun i _ => hc i
    rw [hsucc, Finset.sum_add_distrib]
    simp [Finset.sum_const, Finset.card_univ]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · simp [hsum]
  · have ht : (q + 1) * (q + 1 + 1) / 2 = q * (q + 1) / 2 + (q + 1) := by
      have hEq : (q + 1) * (q + 1 + 1) = q * (q + 1) + 2 * (q + 1) := by ring
      rw [hEq]
      exact Nat.add_mul_div_left _ _ (by decide)
    have hexp : (∑ i, c i) + (q + 1) * (q + 1 + 1) / 2 =
        ((∑ i, b i) + q * (q + 1) / 2) + (p + 2 * (q + 1)) := by
      rw [hsum, ht]
      omega
    have hpow : (-1 : ℤ) ^ (2 * (q + 1)) = 1 := by
      rw [pow_mul]
      simp
    rw [hexp]
    simp only [pow_add, hpow, mul_one, mul_one]
    exact mul_comm _ _

end HodgeAtoms
