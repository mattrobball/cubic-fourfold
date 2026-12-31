module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra

public section
namespace HodgeAtoms.ESeries

/-- The grading meets a finite set of degrees on the support exactly for series
belonging to the finite-degree subalgebra. -/
theorem mem_finiteDegreeSubalgebra_iff {R M : Type*} [CommRing R] [AddCommMonoid M]
    (degree : M →+ ℤ) (energy : M →+ ℝ) (x : TauCeti.NovikovSeries R M energy) :
    x ∈ finiteDegreeSubalgebra (R := R) degree energy ↔ (degree '' x.support).Finite :=
  Iff.rfl

end HodgeAtoms.ESeries
