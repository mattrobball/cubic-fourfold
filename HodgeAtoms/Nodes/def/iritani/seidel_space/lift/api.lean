module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.lift

public noncomputable section

namespace HodgeAtoms

section

variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- Restriction to the fibre over `[1,0]` is the torus Borel pullback along the fibre
inclusion. -/
@[blueprint "HodgeAtoms.seidelRestrictZero_eq"]
theorem seidelRestrictZero_eq :
    seidelRestrictZero k Y =
      @torusBorelPullback Bool Bool Y (SeidelSpace k Y) _ (seidelFibreAction 0 Y) _ _ _ _
        (seidelFibreAction_continuousSMul 0 Y) (seidelSpaceAction_continuousSMul k Y)
        (MonoidHom.id _) continuous_id (seidelFibreZero k Y) (seidelFibreZero_equivariant k Y) := by
  simp only [seidelRestrictZero]

end

end HodgeAtoms
