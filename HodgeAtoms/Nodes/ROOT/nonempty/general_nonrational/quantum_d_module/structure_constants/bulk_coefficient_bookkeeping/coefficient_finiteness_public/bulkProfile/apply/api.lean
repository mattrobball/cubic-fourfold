module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile

public section

namespace HodgeAtoms

/-- The profile of a word counts the positions carrying a label. -/
theorem bulkProfile_apply {J : Type*} [LinearOrder J] [Fintype J] {m : ℕ} (ℓ : Fin m → J)
    (j : J) : bulkProfile ℓ j = (Finset.univ.filter fun a => ℓ a = j).card := by
  rw [bulkProfile.eq_def]

end HodgeAtoms
