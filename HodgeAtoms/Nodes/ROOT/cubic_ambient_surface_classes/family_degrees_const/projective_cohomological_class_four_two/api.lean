module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

/-- In cycle degree `2` on a smooth projective complex fourfold, the cohomological cycle class
is the Poincaré dual of the rational homological cycle class. -/
theorem projectiveCohomologicalClass_four_two
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left]
    [IsLocallyNoetherian X.left] [IsProjective X.hom]
    [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [SmoothOfRelativeDimension 4 X.hom]
    (a : TensorProduct ℤ ℚ (ChowGroup X.left 2)) :
    projectiveCohomologicalClass X 4 2 a =
      (smoothProjectivePoincareDuality X 4 2 (by decide)).toLinearMap
        (projectiveCycleClass X 2 a) := by
  rfl

end HodgeAtoms
