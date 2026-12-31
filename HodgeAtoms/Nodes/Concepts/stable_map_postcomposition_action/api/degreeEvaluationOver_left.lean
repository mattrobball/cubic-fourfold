module

public meta import HodgeAtoms.Blueprint.Attr
import all HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api

public section

open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack

namespace HodgeAtoms

/-- The underlying target map of a marked evaluation is the marked section followed by
the family map and the projection to the target. -/
@[blueprint "gw_degree_evaluation_over_on_marking"]
theorem degreeEvaluationOver_left (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ))) (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    ∀ ξ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op T⟩,
      (degreeEvaluationOver Y n β T i ξ).left =
        ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom := by
  intro ξ
  let _ := degreeStableMapProperty_isClosed Y n β
  let t := ((universalSections Y n β i).app ⟨op T⟩).toFunctor.obj ξ
  change yoneda.preimage (t.snd.val.section_.hom ≫ t.iso.inv.hom.iso.hom.1.left.hom) ≫
      t.fst.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom = _
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst Y.structureMap T.hom)
      (universalSections_eval_section Y n β i T ξ)).trans (Category.assoc _ _ _))

end HodgeAtoms
