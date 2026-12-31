module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkProfile

public section

namespace HodgeAtoms

/-- The multiplicity profile of the empty tuple is zero at every label. -/
@[blueprint "bulk_profile_empty"]
theorem bulkProfile_empty {J : Type*} [LinearOrder J] [Fintype J] (x : Fin 0 → J) (j : J) :
    bulkProfile x j = 0 := by
  rw [bulkProfile.eq_def]
  simp

end HodgeAtoms
