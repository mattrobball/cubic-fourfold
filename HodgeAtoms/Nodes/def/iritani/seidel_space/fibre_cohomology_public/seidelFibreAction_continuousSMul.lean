module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCharacter_continuous

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]


omit [ContinuousSMul ℂˣ Y] in
/-- The action on a fibre of a Seidel fibration is continuous. -/
theorem seidelFibreAction_continuousSMul [ContinuousSMul ℂˣ Y] :
    letI := seidelFibreAction k Y
    ContinuousSMul (Bool → ℂˣ) Y :=
  letI := seidelFibreAction k Y
  ⟨((seidelFibreCharacter_continuous k).comp continuous_fst).smul continuous_snd⟩







end

section





end

end HodgeAtoms
