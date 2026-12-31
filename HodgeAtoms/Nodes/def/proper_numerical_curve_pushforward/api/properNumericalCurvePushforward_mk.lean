module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

/-- The induced numerical pushforward sends the class represented by a one-cycle to the class
of its dimension-weighted cycle pushforward. -/
@[blueprint "properNumericalCurvePushforward_mk"]
theorem properNumericalCurvePushforward_mk
    {K : Type*} [Field K] {V W : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)}
    {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w]
    (f : V ⟶ W) [IsProper f] (hbase : f ≫ w = v)
    (z : HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V) :
    properNumericalCurvePushforward f hbase (QuotientAddGroup.mk z) =
      QuotientAddGroup.mk
        (⟨AlgebraicCycle.map f (fun x : V => Order.height x)
            (fun y : W => Order.height y) z.1,
          properCycleMap_support f hbase z⟩ :
          HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W) := by
  simp [properNumericalCurvePushforward, QuotientAddGroup.map_mk]

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
