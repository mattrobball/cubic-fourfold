module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom_bijective

@[expose] public noncomputable section

namespace HodgeAtoms





variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]



/-- The canonical isomorphism `Φ_k` between the equivariant cohomology rings of the fibres of a
Seidel fibration over `[1,0]` and `[0,1]`, induced by the identity of the underlying fibres. -/
@[blueprint "seidel_transport"]
def seidelTransport : SeidelFibreCohomology 0 Y ≃ₐ[ℂ] SeidelFibreCohomology k Y :=
  AlgEquiv.ofBijective (seidelTransportHom k Y) (seidelTransportHom_bijective k Y)




end HodgeAtoms
