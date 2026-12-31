module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom

public section

namespace HodgeAtoms

/-- The transport homomorphism is the equivariant pullback along the identity over the shear. -/
theorem seidelTransportHom_def (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] :
    seidelTransportHom k Y =
      @torusBorelPullback Bool Bool Y Y _ (seidelFibreAction k Y) _ (seidelFibreAction 0 Y) _ _
        (seidelFibreAction_continuousSMul k Y) (seidelFibreAction_continuousSMul 0 Y)
        (seidelTorusShear k) (seidelTorusShear_continuous k) (ContinuousMap.id Y) (fun t y => by
          change seidelFibreCharacter k t • y = seidelFibreCharacter 0 (seidelTorusShear k t) • y
          rw [seidelFibreCharacter_zero_shear]) := by
  rfl

end HodgeAtoms
