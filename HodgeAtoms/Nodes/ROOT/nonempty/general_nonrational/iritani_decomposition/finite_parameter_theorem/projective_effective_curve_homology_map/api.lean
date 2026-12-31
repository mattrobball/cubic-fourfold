module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.projective_effective_curve_homology_map

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology

namespace HodgeAtoms

/-- The curve-monoid pushforward is the underlying integral homology pushforward. -/
theorem projectiveEffectiveCurveHomologyMap_apply
    {X Y : Over (Spec (CommRingCat.of ℂ))} (f : X ⟶ Y)
    (β : projectiveEffectiveCurveHomology X) :
    (projectiveEffectiveCurveHomologyMap f β).1 =
      IntegralKronecker.integralHomologyMap 2 (TopCat.ofHom (Point.continuousMap f)) β.1 :=
  by rfl

end HodgeAtoms
