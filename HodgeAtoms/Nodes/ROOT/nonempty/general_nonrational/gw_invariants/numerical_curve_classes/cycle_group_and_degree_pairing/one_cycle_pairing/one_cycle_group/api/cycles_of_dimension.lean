module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.api
public import TauCeti.AlgebraicGeometry.Chow.Basic

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- The numerical one-cycle model uses the same subgroup of integral cycles as the
dimension-one subgroup in the Chow construction. -/
@[blueprint "one_cycle_group_eq_cycles_of_dimension"]
theorem oneCycleGroup_eq_cyclesOfDimension (X : Scheme) :
    oneCycleGroup X = cyclesOfDimension X 1 := by
  ext u
  rw [oneCycleGroup_mem_iff]
  rw [mem_cyclesOfDimension_iff]
  constructor
  · intro hu x hx
    exact mem_pointsOfDimension.mpr ⟨1, hu x hx, rfl⟩
  · intro hu x hx
    obtain ⟨n, hn, he⟩ := mem_pointsOfDimension.mp (hu hx)
    have hn' : n = 1 := by exact_mod_cast he
    simpa [hn'] using hn

end HodgeAtoms
