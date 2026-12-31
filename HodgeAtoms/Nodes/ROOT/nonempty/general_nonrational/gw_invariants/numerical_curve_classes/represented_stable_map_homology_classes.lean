module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.marked_map_point_image_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- Integral homology classes represented by genus-zero stable maps of numerical class `a`. -/
@[blueprint "gw_represented_stable_map_homology_classes"]
def representedStableMapHomologyClasses
    (Y : Over (Spec (.of ℂ))) [IsProper Y.hom]
    (a : effectiveNumericalCurveClasses Y.hom) :
    Set (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y)) :=
  letI : LocallyOfFiniteType (Over.mk (𝟙 (Spec (.of ℂ)))).hom :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of ℂ))))
  {β | ∃ (n : ℕ) (F : Stack.GenusZeroStableMap Y n β (Over.mk (𝟙 (Spec (.of ℂ))))),
    QuotientAddGroup.mk (markedMapPointImageCycle Y.hom F.toStableMap.obj) = a.1}

end HodgeAtoms
