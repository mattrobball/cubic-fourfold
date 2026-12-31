module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCharacter_continuous
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear

@[expose] public noncomputable section

namespace HodgeAtoms


/-- The torus homomorphism `(t, b) ↦ (t b^(-k), b)` is continuous. -/
theorem seidelTorusShear_continuous (k : ℤ) : Continuous (seidelTorusShear k) :=
  continuous_pi fun i => by
    cases i
    · exact continuous_apply false
    · exact seidelFibreCharacter_continuous k










end HodgeAtoms
