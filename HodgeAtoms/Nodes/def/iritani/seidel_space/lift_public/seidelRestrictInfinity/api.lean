module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Restriction to the fibre over `[0,1]` is the torus Borel pullback along the fibre
inclusion. -/
@[blueprint "HodgeAtoms.seidelRestrictInfinity_eq"]
theorem seidelRestrictInfinity_eq :
    seidelRestrictInfinity k Y =
      @torusBorelPullback Bool Bool Y (SeidelSpace k Y) _ (seidelFibreAction k Y) _ _ _ _
        (seidelFibreAction_continuousSMul k Y) (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id (seidelFibreInfinity k Y)
        (seidelFibreInfinity_equivariant k Y) := by
  simp only [seidelRestrictInfinity]

end

end HodgeAtoms
