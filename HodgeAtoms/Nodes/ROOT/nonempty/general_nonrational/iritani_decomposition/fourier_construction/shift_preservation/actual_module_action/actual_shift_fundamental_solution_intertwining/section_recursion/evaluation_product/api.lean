module
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.restrictMarkedMapStrictSliceAction
import all HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.fiberObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_at_section
import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback_projections
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.descended_action.api
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.degreeStableMapAct_evaluation_equivariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action_public.sliceExtensionDmStackGroupAction_smul
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)


/-- The fiber of the strict action on a slice object is the action on the family. -/
theorem stableMap_slice_fiber (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (Uo : Over (Spec (.of ℂ))) (gp : Uo ⟶ T.X)
    (ξf : letI := degreeStableMapProperty_isClosed Y n β
      (degreeStableMapProperty Y n β).fullsubcategory.obj ⟨op Uo⟩) :
    ((degreeStableMapStrictSliceAction Y T hT n β).fiberObj
        ⟨⟨Uo, ξf⟩, rfl⟩ gp).1.fiber
      = (degreeStableMapAct Y T hT n β Uo gp).obj ξf := by
  rfl


open MonoidalCategory CartesianMonoidalCategory

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On the product with the torus, the pair of the group coordinate
and the marked evaluation intertwines both projection and action. -/
theorem evaluation_product_action (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver T) [ModObj (T).X Y.over]
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (m : Fin n) :
    let M := (stableMapEquivariantChowStack Y T hT n β (𝟙 T)).toStackOver
    let act := (torusStableMapPostcompositionAction Y T hT n β).descendedAction
    let ev := stableMapMarkedEvaluationOver Y T hT n β (𝟙 T) m
    let P := groupSchemeActionProduct (T).X M
    let p : StackInGroupoids.Hom P.X M.X := groupSchemeActionProjectionPseudofunctor (T).X M
    let g := actFst (G := (T).X) M.toBase
    ∃ v : StackInGroupoids.Hom P.X (schemeStack ((T).X ⊗ Y.over).left),
      v.vcomp (schemeStackMap (fst (T).X Y.over).left) = g ∧
      p.vcomp ev.left = v.vcomp (schemeStackMap (snd (T).X Y.over).left) ∧
      act.smul.vcomp ev.left = v.vcomp (schemeStackMap γ[(T).X, Y.over].left) := by
  intro M act ev P p g
  have w : g.vcomp (schemeStackMap (T).X.hom) =
      (p.vcomp ev.left).vcomp (schemeStackMap Y.structureMap) := by
    apply strongTrans_eq_of_pt (P := yoneda.obj S)
    intro V x
    have h := congrArg (fun z : StackInGroupoids.Hom M.X (schemeStack S) =>
      ((z.app ⟨op V⟩).toFunctor.obj x.snd).down.as) (Over.w ev)
    exact (Discrete.eq_of_hom x.iso.hom).trans h.symm
  let v := schemeStackMapToSchemePullback (T).X.hom Y.structureMap g (p.vcomp ev.left) w
  have pr := schemeStackMapToSchemePullbackProjections (T).X.hom Y.structureMap g (p.vcomp ev.left) w
  refine ⟨v, ?_, ?_, ?_⟩
  · apply strongTrans_eq_of_pt (P := yoneda.obj (T).X.left)
    intro U x
    exact (pr ⟨op U⟩ x).1
  · apply strongTrans_eq_of_pt (P := yoneda.obj Y.scheme)
    intro U x
    exact (pr ⟨op U⟩ x).2.1.symm
  apply strongTrans_eq_of_pt (P := yoneda.obj Y.scheme)
  intro U a
  rcases a with ⟨afst, asnd, aiso⟩
  rcases asnd with ⟨⟨Uo, ξf⟩, h2⟩
  change Uo.left = U at h2
  subst U
  set evF := degreeEvaluationOver Y n β Uo m ξf with hevFdef
  let gp : Uo ⟶ (T).X := sliceExtensionActionGroupPoint
    (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) _
    ⟨afst, ⟨⟨Uo, ξf⟩, rfl⟩, aiso⟩
  have hactEq : act.smul = sliceExtensionActionMorphism
      (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
      (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β)
      (degreeStableMapStrictSliceAction Y T hT n β) := by
    exact (congrArg (fun a => a.smul)
      (torusStableMapPostcompositionAction_descendedAction Y T hT n β)).trans
      (sliceExtensionDmStackGroupAction_smul _ _ _)
  have hactApp : ((act.smul.app ⟨op Uo.left⟩).toFunctor.obj
        ⟨afst, ⟨⟨Uo, ξf⟩, rfl⟩, aiso⟩)
      = (degreeStableMapStrictSliceAction Y T hT n β).fiberObj
        ⟨⟨Uo, ξf⟩, rfl⟩ gp := by
    rw [hactEq]
    rfl
  have hEqA : ((ev.left.app ⟨op Uo.left⟩).toFunctor.obj
      ⟨⟨Uo, ξf⟩, rfl⟩).down.as = evF.left := by
    exact congrArg (fun q : ULift.{1} (Discrete (Uo.left ⟶ Y.scheme)) => q.down.as)
      (eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) m Uo ξf))
  have hξact : ((degreeStableMapStrictSliceAction Y T hT n β).fiberObj
        ⟨⟨Uo, ξf⟩, rfl⟩ gp).1.fiber
      = (degreeStableMapAct Y T hT n β Uo gp).obj ξf := by
    exact stableMap_slice_fiber Y T hT n β Uo gp ξf
  have hEvAct : ((ev.left.app ⟨op Uo.left⟩).toFunctor.obj
        ((degreeStableMapStrictSliceAction Y T hT n β).fiberObj
          ⟨⟨Uo, ξf⟩, rfl⟩ gp)).down.as
      = (ULift.down (((evaluationMorphisms Y n β m).app ⟨op Uo⟩).toFunctor.obj
          ((degreeStableMapAct Y T hT n β Uo gp).obj ξf))).as := by
    have h2' := congrArg (fun q : ULift (Discrete (Uo.left ⟶ Y.scheme)) => q.down.as)
      (eq_of_heq (stableMapMarkedEvaluationOver_obj Y T hT n β (𝟙 T) m Uo
        ((degreeStableMapStrictSliceAction Y T hT n β).fiberObj ⟨⟨Uo, ξf⟩, rfl⟩ gp).1.fiber))
    refine h2'.trans ?_
    rw [degreeEvaluationOver_left_eq_eval, hξact]
  have hequiv2 : (ULift.down (((evaluationMorphisms Y n β m).app
        ⟨op Uo⟩).toFunctor.obj
        ((degreeStableMapAct Y T hT n β Uo gp).obj ξf))).as
      = (gp • evF).left := by
    exact degreeStableMapAct_evaluation_equivariant Y T hT n β Uo gp m ξf
  let x : P.X.toSchPseudofunctor.obj ⟨op Uo.left⟩ := ⟨afst, ⟨⟨Uo, ξf⟩, rfl⟩, aiso⟩
  have hv : ((v.app ⟨op Uo.left⟩).toFunctor.obj x).down.as = (lift gp evF).left := by
    refine ((pr ⟨op Uo.left⟩ x).2.2 (lift gp evF).left ?_ ?_).symm
    · exact congrArg Over.Hom.left (lift_fst gp evF)
    · exact (congrArg Over.Hom.left (lift_snd gp evF)).trans hEqA.symm
  change ((ev.left.app ⟨op Uo.left⟩).toFunctor.obj
      ((act.smul.app ⟨op Uo.left⟩).toFunctor.obj ⟨afst, ⟨⟨Uo, ξf⟩, rfl⟩, aiso⟩)).down.as =
    ((v.app ⟨op Uo.left⟩).toFunctor.obj x).down.as ≫ γ[(T).X, Y.over].left
  rw [hactApp, hEvAct, hequiv2, hv]
  rfl

end HodgeAtoms
