module
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.stable_map_lines_action.forgetful
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.faithful
import HodgeAtoms.Nodes.def.stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.faithful.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- An isomorphism of stable maps is determined by its underlying marked curve
isomorphism, also after extending the slice stack to all schemes. -/
theorem bigJFixed_forget_faithful (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ((stableMapExplicitAbsoluteForgetful Y n β).app T).toFunctor.Faithful := by
  let _ := degreeStableMapProperty_isClosed Y n β
  refine sliceExtensionMap_faithful (stableMapExplicitForgetfulSlice Y n β)
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β) ?_ T.as.unop
  intro U
  let t : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ := ⟨op U⟩
  let a := degreeForgetfulMorphism Y n β
  let b := familiesToMarkedLift n (Spec (.of ℂ))
  have ha : (a.app t).toFunctor.Faithful := forgetfulMorphismOn_faithful (degreeStableMapProperty Y n β) t
  have hb : (b.app t).toFunctor.Faithful := by
    have aux (C : Type 1) [Category.{1} C] [LocallySmall.{0} C] :
        (ShrinkHoms.functor.{0} C ⋙ ULiftHom.up.{0,1,1}).Faithful := by
      refine ⟨?_⟩
      intro x y f g h
      exact (equivShrink.{0} _).injective (congrArg ULift.down h)
    exact aux ((markedCurveFamilies.{0} n).obj ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.obj t))
  have hf : ((a ≫ b).app t).toFunctor.Faithful :=
    inferInstanceAs ((a.app t).toFunctor ⋙ (b.app t).toFunctor).Faithful
  have aux {F G : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
      (p : F.comp catULift.{1} ⟶ G.comp catULift.{1}) (hp : (p.app t).toFunctor.Faithful) :
      ((unliftStrongTrans p).app t).toFunctor.Faithful := by
    refine ⟨?_⟩
    intro x y f g h
    rw [unliftStrongTrans_app_map, unliftStrongTrans_app_map] at h
    have he : (p.app t).toFunctor.map (ULift.up f) =
        (p.app t).toFunctor.map (ULift.up g) := ULift.ext h
    exact congrArg ULift.down ((p.app t).toFunctor.map_injective he)
  exact aux (F := (degreeStableMapProperty Y n β).fullsubcategory)
    (G := prestableCurveStack n (Spec (.of ℂ))) (a ≫ b) hf
end HodgeAtoms.Stack
