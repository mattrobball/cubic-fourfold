module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology

public section

namespace HodgeAtoms

/-- Evaluate the fibre character in the torus and loop coordinates. -/
theorem seidelFibreCharacter_apply (k : ℤ) (t : Bool → ℂˣ) :
    seidelFibreCharacter k t = t true * t false ^ (-k) := by
  rfl

end HodgeAtoms
