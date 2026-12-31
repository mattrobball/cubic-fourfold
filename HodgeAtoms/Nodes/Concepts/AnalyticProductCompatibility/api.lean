module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility
import all HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

/-- The product homeomorphism on complex points is given by the two projections. -/
theorem analyticProductCompatibility_apply (X Y : Over (Spec (CommRingCat.of ℂ)))
    (z : ComplexPoint (X ⊗ Y)) :
    analyticProductCompatibility X Y z =
      (Point.map (fst X Y) z, Point.map (snd X Y) z) := by
  rfl

end HodgeAtoms
