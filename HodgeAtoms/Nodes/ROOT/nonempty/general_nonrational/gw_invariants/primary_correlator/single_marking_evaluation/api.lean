module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- The point of `Y` obtained by evaluating a stable-map family at marking `k` through
`singleMarkingEvaluation` is the underlying morphism of `degreeEvaluationOver` at `k`. -/
theorem singleMarkingEvaluation_pt_inclFibre (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (k : Fin n) (R : Scheme.{0}) (s : R ⟶ Spec (.of ℂ))
    (η : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op (Over.mk s)⟩) :
    pt (yoneda.obj Y.over.left)
      (((singleMarkingEvaluation Y n β k).left.app ⟨op R⟩).toFunctor.obj
        ((inclFibre R s).obj η)) =
      (degreeEvaluationOver Y n β (Over.mk s) k η).left := by
  show pt (yoneda.obj (schemePower Y.over n).left)
      (((evaluationProductMorphism Y n β).left.app ⟨op R⟩).toFunctor.obj
        ((inclFibre R s).obj η)) ≫
      WidePullback.π (fun _ : Fin n => Y.over.hom) k = _
  rw [HodgeAtoms.Stack.evaluationProductMorphism_onFamily]
  exact WidePullback.lift_π _ _ _ _ _

end HodgeAtoms
