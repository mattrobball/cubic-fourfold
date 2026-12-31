module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation
import all HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_evaluation

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

/-- The underlying cycle of the proper pushforward uses height on both schemes. -/
theorem pushOneCycle_val {V W : Scheme.{0}} {v : V ⟶ Spec (CommRingCat.of ℂ)}
    {w : W ⟶ Spec (CommRingCat.of ℂ)} (f : V ⟶ W) [IsProper f]
    (hbase : f ≫ w = v) (z : oneCycleGroup V) :
    (pushOneCycle f hbase z).val = AlgebraicCycle.map f (fun x : V => Order.height x)
      (fun y : W => Order.height y) z.val := by
  unfold pushOneCycle
  rfl

end HodgeAtoms
