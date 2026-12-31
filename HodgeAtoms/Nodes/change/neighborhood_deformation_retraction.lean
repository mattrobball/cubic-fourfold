module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ba4375a1242a4c76837e5be9
public import Mathlib.Topology.Homotopy.Basic
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData

public section

namespace HodgeAtoms


/-- Forgetting the relativity, a strong deformation retraction of a neighborhood
is a homotopy retraction of a neighborhood. -/
def NeighborhoodDeformationRetractionData.toHomotopyRetractionData
    {X : Type*} [TopologicalSpace X] {N : Set X}
    (d : NeighborhoodDeformationRetractionData X N) : HomotopyRetractionData X N :=
  ⟨d.U, d.hU_open, d.hNU, d.i, d.hi_inclusion, d.r, d.hr_retract,
    d.H_rel.toHomotopy.symm⟩

end HodgeAtoms
