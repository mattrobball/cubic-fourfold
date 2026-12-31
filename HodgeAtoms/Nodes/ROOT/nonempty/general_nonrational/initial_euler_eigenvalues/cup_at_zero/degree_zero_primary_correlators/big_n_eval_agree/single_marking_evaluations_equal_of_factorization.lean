module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.single_marking_evaluation.api
import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack

namespace HodgeAtoms

/-- Once the stable-map morphism factors through the base, all its marking evaluations agree. -/
@[blueprint "single_marking_evaluations_equal_of_factorization"]
theorem singleMarkingEvaluationsEqualOfFactorization
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (U : Over (Spec (.of ℂ)))
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩)
    (y : U.left ⟶ Y.scheme) (hy : y ≫ Y.structureMap = U.hom)
    (hfactor : ξ.obj.of.obj.map = ξ.obj.of.obj.curve.toBase ≫
      pullback.lift y (𝟙 U.left) (by simpa using hy))
    (i j : Fin n) :
    pt (yoneda.obj Y.over.left)
      (((singleMarkingEvaluation Y n β i).left.app ⟨op U.left⟩).toFunctor.obj
        ((inclFibre U.left U.hom).obj ξ)) =
    pt (yoneda.obj Y.over.left)
      (((singleMarkingEvaluation Y n β j).left.app ⟨op U.left⟩).toFunctor.obj
        ((inclFibre U.left U.hom).obj ξ)) := by
  have key : ∀ k : Fin n,
      pt (yoneda.obj Y.over.left)
        (((singleMarkingEvaluation Y n β k).left.app ⟨op U.left⟩).toFunctor.obj
          ((inclFibre U.left U.hom).obj ξ)) =
      ξ.obj.of.obj.curve.marking k ≫ ξ.obj.of.obj.map ≫
        pullback.fst Y.structureMap U.hom := by
    intro k
    rw [singleMarkingEvaluation_pt_inclFibre Y n β k U.left U.hom ξ]
    exact degreeEvaluationOver_left Y n β (Over.mk U.hom) k ξ
  rw [key i, key j, hfactor]
  simp [Category.assoc]

end HodgeAtoms
