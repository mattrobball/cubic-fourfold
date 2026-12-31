module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]


/-- Restriction of equivariant classes from the Seidel space to the fibre over `[0,1]`. -/
@[blueprint "seidel_restrict_infinity"]
def seidelRestrictInfinity :
    torusBorelCohomology Bool (SeidelSpace k Y) →ₐ[ℂ] SeidelFibreCohomology k Y :=
  @torusBorelPullback Bool Bool Y (SeidelSpace k Y) _ (seidelFibreAction k Y) _ _ _ _
    (seidelFibreAction_continuousSMul k Y) (seidelSpaceAction_continuousSMul k Y)
    (MonoidHom.id _) continuous_id (seidelFibreInfinity k Y) (seidelFibreInfinity_equivariant k Y)



end

end HodgeAtoms
