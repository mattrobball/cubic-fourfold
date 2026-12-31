module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

public section

open AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

variable {Y : Scheme}

/-- Membership in the one-cycle subgroup means every point with nonzero coefficient has height
one. -/
@[blueprint "HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup_mem_iff"]
theorem oneCycleGroup_mem_iff (z : AlgebraicCycle Y ℤ) :
    z ∈ oneCycleGroup Y ↔ ∀ x, z x ≠ 0 → Order.height x = 1 := by
  constructor
  · intro hz x hx
    exact hz x hx
  · intro h
    exact h

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
