module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_node_syzygy

public section

open Polynomial

namespace HodgeAtoms

universe u

/-- The equation of a node in the coordinates centred at the point `(a, b)`. -/
theorem nodeSectionEquation_def {R : Type u} [CommRing R] (a b : R) :
    nodeSectionEquation a b = C (X - C a) * (X + C (C b)) + C (C a) * X := by
  rfl

end HodgeAtoms
