module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology

@[expose] public noncomputable section

namespace HodgeAtoms


/-- The fibre character is continuous. -/
theorem seidelFibreCharacter_continuous (k : ℤ) : Continuous (seidelFibreCharacter k) :=
  (continuous_apply true).mul ((continuous_apply false).zpow (-k))

section










end

section





end

end HodgeAtoms
