module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properCycleMap_preserves_numerical_kernel

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward



/-- The induced map on numerical curve classes is the quotient map characterized on cycles
by the native dimension weighted proper pushforward. -/
@[blueprint "def.proper_numerical_curve_pushforward"]
noncomputable def properNumericalCurvePushforward
    {K : Type*} [Field K] {V W : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w] (f : V ⟶ W) [IsProper f]
    (hbase : f ≫ w = v) :
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V ⧸ (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v L).ker)) →+
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W ⧸ (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w L).ker)) := by
  classical
  let cycleMap :
      HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup V →+
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.oneCycleGroup W := by
    refine {
      toFun := fun z => ⟨
        AlgebraicCycle.map f (fun x : V => Order.height x)
          (fun y : W => Order.height y) z.1,
        by
          exact properCycleMap_support f hbase z⟩,
      map_zero' := by
        apply Subtype.ext
        ext y
        simp [AlgebraicCycle.map, Function.locallyFinsupp.map],
      map_add' := by
        intro z w
        apply Subtype.ext
        exact AlgebraicGeometry.AlgebraicCycle.map_add f
          (fun x : V => Order.height x) (fun y : W => Order.height y) z.1 w.1
    }
  exact QuotientAddGroup.map
    (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing v L).ker)
    (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W,
      (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing w L).ker)
    cycleMap (by
      intro z hz
      exact properCycleMap_preserves_numerical_kernel f hbase z hz)

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
