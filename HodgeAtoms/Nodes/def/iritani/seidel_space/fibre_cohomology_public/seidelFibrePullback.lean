module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreCharacter_continuous
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback

@[expose] public noncomputable section

namespace HodgeAtoms



section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]





/-- Pullback from `T`-equivariant cohomology along the identity of a fibre, over the fibre
character. -/
def seidelFibrePullback : BorelCohomologyRing Y ℂ →ₐ[ℂ] SeidelFibreCohomology k Y :=
  letI := seidelFibreAction k Y
  letI := seidelFibreAction_continuousSMul k Y
  borelToTorusPullback (seidelFibreCharacter k) (seidelFibreCharacter_continuous k)
    (ContinuousMap.id Y) (fun _ _ => rfl)




end

section





end

end HodgeAtoms
