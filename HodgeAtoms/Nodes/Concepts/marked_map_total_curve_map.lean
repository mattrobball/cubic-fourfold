module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- The map of total spaces of source curves underlying a morphism of the total category of a
pseudofunctor of marked maps: the fibre map followed by the projection from the restricted curve. -/
@[blueprint "marked_map_total_curve_map"]
def markedMapTotalCurveMap {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {A A' : Pseudofunctor.CoGrothendieck P.fullsubcategory} (f : A ⟶ A') :
    A.fiber.obj.of.obj.curve.total ⟶ A'.fiber.obj.of.obj.curve.total :=
  f.fiber.hom.iso.hom.hom.curve.hom ≫
    pullback.fst A'.fiber.obj.of.obj.curve.toBase f.base.left

end HodgeAtoms
