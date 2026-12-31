module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import Mathlib.Analysis.CStarAlgebra.Classes
import TauCeti.Topology.Algebra.ProperAction.Basic

public section

namespace HodgeAtoms

/-- Properness of the scalar action on nonzero vectors implies Hausdorffness of the associated
finite Borel quotient. -/
@[blueprint "finite_borel_atlas_separation_from_proper_vector_action"]
theorem finiteBorelAtlasSeparationFromProperVectorAction
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (s : ℕ)
    (hproper : ProperSMul ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))) :
    T2Space (borelApproximation Y s) := by
  letI : MulAction ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) :=
    SubMulAction.mulAction _
  letI : MulAction ℂˣ ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) :=
    Prod.mulAction
  haveI : ProperSMul ℂˣ (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) := hproper
  haveI : ProperSMul ℂˣ ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y) :=
    TauCeti.properSMul_prod
  change T2Space (Quotient (MulAction.orbitRel ℂˣ
    ((Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) × Y)))
  infer_instance

end HodgeAtoms
