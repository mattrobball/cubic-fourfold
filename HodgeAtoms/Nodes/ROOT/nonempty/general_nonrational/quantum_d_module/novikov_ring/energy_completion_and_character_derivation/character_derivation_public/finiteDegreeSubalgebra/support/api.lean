module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra

public section
namespace HodgeAtoms.ESeries

theorem finiteDegreeSubalgebra_support {R M : Type*} [CommRing R] [AddCommMonoid M]
    (degree : M →+ ℤ) (energy : M →+ ℝ)
    (a : finiteDegreeSubalgebra (R := R) degree energy) :
    (degree '' a.val.support).Finite := by
  exact a.property

end HodgeAtoms.ESeries
