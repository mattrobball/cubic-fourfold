module

public import HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation
import all HodgeAtoms.Nodes.Concepts.stable_map_chow_evaluation

/-!
# The marked evaluation of the stable map stack depends only on the evaluation of families
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- If the evaluations of every family of stable maps at two markings agree, then the two
equivariant evaluation maps of the stable map stack agree. -/
theorem stableMapChowEvaluation_congr (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) (i j : Fin n)
    (h : letI := degreeStableMapProperty_isClosed Y n β
      ∀ (U : Over (Spec (CommRingCat.of ℂ)))
        (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩),
        degreeEvaluationOver Y n β U i x = degreeEvaluationOver Y n β U j x) :
    stableMapChowEvaluation Y T hT n β ρ i = stableMapChowEvaluation Y T hT n β ρ j := by
  have key : (stableMapLabelledEvaluation Y T hT n β i).choose =
      (stableMapLabelledEvaluation Y T hT n β j).choose :=
    (stableMapLabelledEvaluation Y T hT n β j).choose_spec.2 _ fun U x =>
      ((stableMapLabelledEvaluation Y T hT n β i).choose_spec.1 U x).trans (h U x)
  unfold stableMapChowEvaluation
  rw [key]

end HodgeAtoms.Stack
