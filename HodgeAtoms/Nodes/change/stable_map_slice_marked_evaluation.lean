module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.evaluation_morphisms

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] degreeStableMapProperty_isClosed

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
  (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (j : Fin n)

/-- The evaluation at marking `j` on the degree-`β` stable-map stack over `Spec ℂ`: on every
test object `U` it sends a family `x` to the morphism `U ⟶ Y` obtained by evaluating at the
marking. -/
@[blueprint "stable_map_slice_marked_evaluation"]
def stableMapSliceMarkedEvaluation :
    (degreeStableMapProperty Y n β).fullsubcategory ⟶
      Pseudofunctor.ofPresheaf.{1} (yoneda.obj Y.over) :=
  strongTransToOfPresheaf.{1}
    (fun a x => degreeEvaluationOver Y n β a.as.unop j x)
    (fun a x x' φ => by
      apply Over.OverMorphism.ext
      refine (degreeEvaluationOver_left_eq_eval Y n β a.as.unop j x).trans
        (Eq.trans ?_ (degreeEvaluationOver_left_eq_eval Y n β a.as.unop j x').symm)
      exact Discrete.eq_of_hom
        (((evaluationMorphisms Y n β j).app a).toFunctor.map (ULift.up φ)).down)
    (fun {a b} f x => by
      apply Over.OverMorphism.ext
      refine (degreeEvaluationOver_left_eq_eval Y n β b.as.unop j _).trans
        (Eq.trans ?_ (congrArg (f.as.unop.left ≫ ·)
          (degreeEvaluationOver_left_eq_eval Y n β a.as.unop j x)).symm)
      exact Discrete.eq_of_hom
        (((evaluationMorphisms Y n β j).naturality f).hom.toNatTrans.app x).down)

/-- On objects, the slice marked evaluation is the evaluation of the family at the marking. -/
theorem stableMapSliceMarkedEvaluation_obj (U : Over (Spec (.of ℂ)))
    (x : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩) :
    ((((stableMapSliceMarkedEvaluation Y n β j).app ⟨op U⟩).toFunctor.obj x).down.as :
      U ⟶ Y.over) = degreeEvaluationOver Y n β U j x := by
  unfold stableMapSliceMarkedEvaluation
  generalize_proofs hclosed hmap hnat
  exact strongTransToOfPresheaf_obj.{1} _ hmap hnat _ _

end HodgeAtoms
