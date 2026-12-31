module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

namespace HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward

@[blueprint "HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_numericalCurveClassOfMap"]
theorem properNumericalCurvePushforward_numericalCurveClassOfMap
    {K : Type*} [Field K] {V W C : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)} {w : W ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w] (g : V ⟶ W) [IsProper g] (hbase : g ≫ w = v)
    [IsNoetherian C] (f : C ⟶ V) :
    properNumericalCurvePushforward g hbase (numericalCurveClassOfMap v f) =
      QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf W,
        (oneCyclePairing w L).ker)
        ⟨AlgebraicCycle.map g (fun x : V => Order.height x)
          (fun y : W => Order.height y)
          (stable_map_image_cycle.imageCycle f).1, by
            exact properCycleMap_support g hbase (stable_map_image_cycle.imageCycle f)⟩ := by
  rw [HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk]
  simpa using
    HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
      g hbase (stable_map_image_cycle.imageCycle f)

end HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward
