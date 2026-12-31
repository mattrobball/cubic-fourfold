module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open AlgebraicGeometry

variable (Y : Scheme)

/-! `Order.height x = 1` says that the irreducible closed subset whose generic point is `x` has
dimension one. Such points are the curve indices in Mathlib's generic-point presentation of
algebraic cycles. -/


/-- A locally finite algebraic cycle on a compact scheme has finite support. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.finite_support"]
theorem support_finite [CompactSpace Y] (z : oneCycleGroup Y) : z.1.support.Finite := by
  have hloc : LocallyFiniteSupport (z.1 : Y → ℤ) :=
    Function.locallyFinsupp.locallyFiniteSupport z.1
  simpa using
    (LocallyFiniteSupport.finite_inter_support_of_isCompact hloc
      (CompactSpace.isCompact_univ : IsCompact (Set.univ : Set Y)))


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
