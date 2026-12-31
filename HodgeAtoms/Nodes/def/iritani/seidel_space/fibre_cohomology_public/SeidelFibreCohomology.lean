module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



/-- The `T × ℂˣ`-equivariant cohomology of a fibre of a Seidel fibration. -/
abbrev SeidelFibreCohomology : Type :=
  letI := seidelFibreAction k Y
  torusBorelCohomology Bool Y






end

section





end

end HodgeAtoms
