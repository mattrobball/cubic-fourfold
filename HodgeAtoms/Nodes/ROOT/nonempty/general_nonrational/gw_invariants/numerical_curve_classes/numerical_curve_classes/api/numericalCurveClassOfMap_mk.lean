module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

@[blueprint "HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap_mk"]
theorem numericalCurveClassOfMap_mk
    {k : Type*} [Field k] {Y : Scheme}
    (p : Y ⟶ Spec (CommRingCat.of k)) [IsProper p]
    {C : Scheme} [IsNoetherian C] (f : C ⟶ Y) :
    numericalCurveClassOfMap p f =
      QuotientAddGroup.mk' (⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        (oneCyclePairing p L).ker)
        (stable_map_image_cycle.imageCycle f) := by
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
