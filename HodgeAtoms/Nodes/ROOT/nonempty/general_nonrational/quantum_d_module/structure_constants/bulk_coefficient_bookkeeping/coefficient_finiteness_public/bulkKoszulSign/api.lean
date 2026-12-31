module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.swap_first_two_inversion_sum

public section

namespace HodgeAtoms

/-- The Koszul sign of the empty tuple is `1`. -/
@[blueprint "bulk_koszul_sign_empty"]
theorem bulkKoszulSign_empty {J : Type*} [LinearOrder J] (w : J → ℤ) (x : Fin 0 → J) :
    bulkKoszulSign w x = 1 := by
  rw [bulkKoszulSign.eq_def]
  simp

/-- The Koszul sign of the transposition of the first two entries is `-1` exactly when
both of their weights are odd, and `1` otherwise. -/
@[blueprint "HodgeAtoms.bulkKoszulSign_swap_first_two"]
theorem bulkKoszulSign_swap_first_two (n : ℕ) (w : Fin (n + 2) → ℤ) :
    bulkKoszulSign w (Equiv.swap 0 1) =
      if Odd (w 0) ∧ Odd (w 1) then -1 else 1 := by
  rw [bulkKoszulSign.eq_def, swapFirstTwoInversionSum n w]
  by_cases h : Odd (w 0) ∧ Odd (w 1) <;> simp [h]

/-- The Koszul sign is `(-1)` to the inversion count. -/
theorem bulkKoszulSign_pow_eq {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ} (ℓ : Fin m → J) :
    bulkKoszulSign w ℓ =
      (-1 : ℤ) ^ (∑ a : Fin m, ∑ b : Fin m,
        if a < b ∧ Odd (w (ℓ a)) ∧ Odd (w (ℓ b)) ∧ ℓ b < ℓ a then 1 else 0) := by
  rw [bulkKoszulSign.eq_def]

end HodgeAtoms
