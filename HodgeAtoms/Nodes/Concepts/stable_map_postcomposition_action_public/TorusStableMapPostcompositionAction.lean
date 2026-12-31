module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.torusStableMapDescendedActionMorphism
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapCoherentAction

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms

universe u r

section TopLevelPackage

open HodgeAtoms.Nodes.def.stack_layer.slice_extension




/-- Bundled split-torus postcomposition action on the genus-zero fixed-degree stable-map stack
`M_{0,n}(Y, β)` (`stableMapDMRealization Y n β`), including degree preservation, coherent
fiberwise slice action, descended algebraic stack action with over-base, unit, and multiplication
laws, forgetful invariance, and marking evaluation equivariance. -/
structure TorusStableMapPostcompositionAction (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) where
  /-- Postcomposition by any `U`-point of the split torus `T` preserves the descended degree-`β`
  condition. -/
  degree_preserved : ∀ (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U))
      (ξ : MarkedMapObject Y.structureMap U.hom n),
    markedMapDescendedDegreeOpen Y.structureMap n U ξ β = ⊤ →
    markedMapDescendedDegreeOpen Y.structureMap n U
      ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n U g).obj ξ) β = ⊤
  /-- Coherent fiberwise action of `yonedaGrp.obj T` on the degree-`β` stable-map slice stack. -/
  sliceAction :
    letI := degreeStableMapProperty_isClosed Y n β
    CoherentGroupPresheafAction (yonedaGrp.obj T) (degreeStableMapProperty Y n β).fullsubcategory
  /-- The coherent slice action is the canonical action by postcomposition. -/
  sliceAction_eq : sliceAction = degreeStableMapCoherentAction Y T hT n β
  /-- Descended algebraic action on the fixed-degree stable-map stack. -/
  descendedAction : DmStackGroupAction (G := T.X)
    (stableMapDMRealization Y n β).X (stableMapDMRealization Y n β).toBase
  /-- The action morphism is the slice extension of postcomposition. -/
  smul_is_descent : descendedAction.smul = torusStableMapDescendedActionMorphism Y T hT n β
  /-- Invariance of the degree-`β` forgetful morphism to the prestable-curve stack. -/
  forgetful_invariant : ∀ (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U)),
    letI := degreeStableMapProperty_isClosed Y n β
    (ULiftHom.down ⋙ degreeStableMapAct Y T hT n β U g ⋙ ULiftHom.up) ⋙
        ((degreeForgetfulMorphism Y n β).app ⟨op U⟩).toFunctor =
      ((degreeForgetfulMorphism Y n β).app ⟨op U⟩).toFunctor
  /-- Equivariance of each marking evaluation morphism `evaluationMorphisms Y n β i`. -/
  eval_equivariant : ∀ (U : Over (Spec (.of ℂ))) (g : (yonedaGrp.obj T).obj (op U)) (i : Fin n)
      (ξ : letI := degreeStableMapProperty_isClosed Y n β
        ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩),
    letI := degreeStableMapProperty_isClosed Y n β
    let ξ₀ : (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op U⟩ := ξ
    let g' : U ⟶ T.X := g
    let gξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩ :=
      (degreeStableMapAct Y T hT n β U g).obj ξ₀
    (ULift.down (((evaluationMorphisms Y n β i).app ⟨op U⟩).toFunctor.obj gξ)).as =
      (g' • degreeEvaluationOver Y n β U i ξ).left




end TopLevelPackage

end HodgeAtoms
