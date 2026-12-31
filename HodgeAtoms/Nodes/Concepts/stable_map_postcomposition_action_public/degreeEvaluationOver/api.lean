module

public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The underlying scheme morphism of `degreeEvaluationOver Y n β U i ξ` is the `i`-th
evaluation morphism `evaluationMorphisms Y n β i` applied to `ξ` over `U`. -/
theorem degreeEvaluationOver_left_eq_eval (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ))) (i : Fin n)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩) :
    (degreeEvaluationOver Y n β U i ξ).left =
      (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj ξ)).as := by
  rfl

end HodgeAtoms
