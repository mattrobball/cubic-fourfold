module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic

@[expose] public section

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open AlgebraicGeometry

variable (Y : Scheme)

/-! `Order.height x = 1` says that the irreducible closed subset whose generic point is `x` has
dimension one. Such points are the curve indices in Mathlib's generic-point presentation of
algebraic cycles. -/

/-- The subgroup of one-cycles, defined by requiring every nonzero coefficient to be at the
generic point of an integral closed curve. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group"]
def oneCycleGroup : AddSubgroup (AlgebraicCycle Y ℤ) where
  carrier := {z | ∀ x, z x ≠ 0 → Order.height x = 1}
  zero_mem' := by
    intro x
    simp
  add_mem' := by
    intro a b ha hb x hx
    by_contra hdim
    have hax : a x = 0 := by
      by_contra hax
      exact hdim (ha x hax)
    have hbx : b x = 0 := by
      by_contra hbx
      exact hdim (hb x hbx)
    exact hx (by simp [hax, hbx])
  neg_mem' := by
    intro a ha x hx
    apply ha x
    simpa using hx



end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
