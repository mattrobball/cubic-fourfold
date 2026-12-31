module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.def.stack_layer.marked_map_slice_pseudofunctor.api

public section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Evaluation at a marking of a family commutes with pullback along a morphism of bases. -/
theorem degreeEvaluationOver_pullback
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    letI := degreeStableMapProperty_isClosed Y m β
    ∀ {A B : Over (Spec (.of ℂ))} (f : B ⟶ A)
      (ξ : ((degreeStableMapProperty Y m β).fullsubcategory).obj ⟨op A⟩) (i : Fin m),
      degreeEvaluationOver Y m β B i
          ((((degreeStableMapProperty Y m β).fullsubcategory).map f.op.toLoc).toFunctor.obj ξ)
        = f ≫ degreeEvaluationOver Y m β A i ξ := by
  letI := degreeStableMapProperty_isClosed Y m β
  intro A B f ξ i
  rw [degreeEvaluationOver_eq_markedMapMark Y m β A i ξ,
    degreeEvaluationOver_eq_markedMapMark Y m β B i
      ((((degreeStableMapProperty Y m β).fullsubcategory).map f.op.toLoc).toFunctor.obj ξ)]
  change markedMapMark (sY := Y.structureMap) m i
      ((markedMapPull Y.structureMap m f).obj ξ.obj) =
    f ≫ markedMapMark (sY := Y.structureMap) m i ξ.obj
  exact markedMapMark_pull (sY := Y.structureMap) m i f ξ.obj

end HodgeAtoms
