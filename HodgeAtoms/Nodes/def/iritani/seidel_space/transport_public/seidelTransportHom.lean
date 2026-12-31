module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelFibreCharacter_zero_shear
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTorusShear_continuous
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback

public noncomputable section

namespace HodgeAtoms





variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

/-- The transport `Φ_k` as an algebra homomorphism: pullback along the identity of the fibres, which
is equivariant along `(t, b) ↦ (t b^(-k), b)`. -/
def seidelTransportHom : SeidelFibreCohomology 0 Y →ₐ[ℂ] SeidelFibreCohomology k Y :=
  @torusBorelPullback Bool Bool Y Y _ (seidelFibreAction k Y) _ (seidelFibreAction 0 Y) _ _
    (seidelFibreAction_continuousSMul k Y) (seidelFibreAction_continuousSMul 0 Y)
    (seidelTorusShear k) (seidelTorusShear_continuous k) (ContinuousMap.id Y) (fun t y => by
      change seidelFibreCharacter k t • y = seidelFibreCharacter 0 (seidelTorusShear k t) • y
      rw [seidelFibreCharacter_zero_shear])






end HodgeAtoms
