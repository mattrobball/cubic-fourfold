module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.forgetfulMorphismOn_postcomp_invariant
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct_evaluation_equivariant
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action_public.sliceExtensionDmStackGroupAction_smul

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

section TopLevelPackage

open HodgeAtoms.Nodes.def.stack_layer.slice_extension





/-- Construct the split-torus `TorusStableMapPostcompositionAction` on `M_{0,n}(Y, β)`. -/
def torusStableMapPostcompositionAction (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    TorusStableMapPostcompositionAction Y T hT n β where
  degree_preserved U g ξ hξ := torus_postcomp_preserves_degree Y T hT n β U g ξ hξ
  sliceAction := degreeStableMapCoherentAction Y T hT n β
  sliceAction_eq := rfl
  descendedAction :=
    letI := degreeStableMapProperty_isClosed Y n β
    sliceExtensionDmStackGroupAction (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      (degreeStableMapStrictSliceAction Y T hT n β)
  smul_is_descent := by
    let _ := degreeStableMapProperty_isClosed Y n β
    exact sliceExtensionDmStackGroupAction_smul (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      (degreeStableMapStrictSliceAction Y T hT n β)
  forgetful_invariant U g := by
    let _ := degreeStableMapProperty_isClosed Y n β
    exact forgetfulMorphismOn_postcomp_invariant (TargetPresheafAction.ofModObj T Y.over) n
      (degreeStableMapProperty Y n β)
      (fun U' g' ξ hξ =>
        degreeStableMapProperty_intro
          (torus_postcomp_preserves_degree Y T hT n β U' g' ξ (degreeStableMapProperty_degree hξ))
          ((isStableMap_postcomp_iff ξ.of.obj
            ((TargetPresheafAction.ofModObj T Y.over).act U' g').hom
            ((TargetPresheafAction.ofModObj T Y.over).act_snd U' g')).2
            (degreeStableMapProperty_stable hξ))) U g
  eval_equivariant U g i ξ := degreeStableMapAct_evaluation_equivariant Y T hT n β U g i ξ



end TopLevelPackage

end HodgeAtoms
