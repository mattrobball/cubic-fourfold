module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreGrading
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport_degree
public import TauCeti.Topology.Algebra.Module.FiniteDimension

@[expose] public noncomputable section

namespace HodgeAtoms





variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]






/-- The inverse transport preserves cohomological degrees. -/
theorem seidelTransport_symm_degree (w : ℤ) :
    (seidelFibreGrading k Y).piece w ≤
      ((seidelFibreGrading 0 Y).piece w).comap (seidelTransport k Y).symm.toLinearMap := by
  intro x hx
  rw [← seidelTransport_degree k Y w] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  change (seidelTransport k Y).symm (seidelTransport k Y a) ∈ (seidelFibreGrading 0 Y).piece w
  rw [AlgEquiv.symm_apply_apply]
  exact ha

end HodgeAtoms
