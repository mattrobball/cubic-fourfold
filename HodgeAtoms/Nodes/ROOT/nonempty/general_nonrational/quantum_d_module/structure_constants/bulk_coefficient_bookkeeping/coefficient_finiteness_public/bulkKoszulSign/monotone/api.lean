module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign

public section

namespace HodgeAtoms

/-- The Koszul sign of a weakly increasing tuple is `1`. -/
theorem bulkKoszulSign_of_monotone {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ}
    (x : Fin m → J) (hx : ∀ a b, a < b → x a ≤ x b) : bulkKoszulSign w x = 1 := by
  rw [bulkKoszulSign.eq_def, Finset.sum_eq_zero, pow_zero]
  intro a _
  refine Finset.sum_eq_zero fun b _ => if_neg fun hc => ?_
  exact absurd hc.2.2.2 (not_lt.mpr (hx a b hc.1))

end HodgeAtoms
