module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.finite_borel_atlas_separation_from_proper_vector_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.finite_borel_nonzero_vector_action_is_proper
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Topology.Algebra.Group.Units

public section

namespace HodgeAtoms

/-- The finite Borel approximation of a compact Hausdorff complex-scalar space is Hausdorff. -/
@[blueprint "finite_borel_atlas_separation"]
theorem finiteBorelAtlasSeparation
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    T2Space (borelApproximation Y s) := by
  have hproper : ProperSMul ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
    finiteBorelNonzeroVectorActionIsProper s
  exact finiteBorelAtlasSeparationFromProperVectorAction Y s hproper

end HodgeAtoms
