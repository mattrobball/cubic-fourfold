module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]




/-- The grading of the equivariant cohomology of a fibre. -/
abbrev seidelFibreGrading : TauCeti.InternalGrading ℂ (SeidelFibreCohomology k Y) ℤ :=
  letI := seidelFibreAction k Y
  torusBorelGrading Bool Y





end

section





end

end HodgeAtoms
