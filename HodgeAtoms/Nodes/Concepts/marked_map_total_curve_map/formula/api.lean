module

public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map
import all HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

/-- The map of total curves is the fibre map followed by the projection from the restricted curve. -/
theorem markedMapTotalCurveMap_eq {B Y : Scheme.{0}} {sY : Y ⟶ B} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {A A' : Pseudofunctor.CoGrothendieck P.fullsubcategory} (f : A ⟶ A') :
    markedMapTotalCurveMap P f = f.fiber.hom.iso.hom.hom.curve.hom ≫
      pullback.fst A'.fiber.obj.of.obj.curve.toBase f.base.left := by
  unfold markedMapTotalCurveMap
  rfl

end HodgeAtoms
