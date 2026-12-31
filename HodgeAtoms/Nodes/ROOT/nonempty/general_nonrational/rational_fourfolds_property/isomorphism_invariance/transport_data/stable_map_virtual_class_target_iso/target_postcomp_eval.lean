module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action.api.degreeEvaluationOver_left
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

noncomputable section

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Stack

universe u

/-- The `i`-th projection of the fiber power is the `i`-th component of the universal lift. -/
theorem schemePowerLift_proj {S : Scheme.{u}} (Y : Over S) (n : ℕ) {T : Over S}
    (f : Fin n → (T ⟶ Y)) (i : Fin n) :
    schemePowerLift Y n f ≫
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.hom) i) :
            schemePower Y n ⟶ Y) = f i := by
  apply Over.OverMorphism.ext
  change (WidePullback.lift T.hom (fun j => (f j).left)
      (fun j => Over.w (f j))) ≫
      WidePullback.π (fun _ : Fin n => Y.hom) i = (f i).left
  rw [WidePullback.lift_π]

/-- Under a target isomorphism, the lift of the postcomposed family is precomposition of the
lift with the induced map of fiber powers. -/
theorem schemePowerLift_targetIso
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    {T : Over (Spec (.of ℂ))} (f : Fin n → (T ⟶ Y.over)) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let pow : schemePower Y.over n ⟶ schemePower Y'.over n :=
      schemePowerLift Y'.over n (fun i =>
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) :
            schemePower Y.over n ⟶ Y.over) ≫ eO)
    (schemePowerLift Y'.over n (fun i => f i ≫ eO)).left =
      (schemePowerLift Y.over n f).left ≫ pow.left := by
  dsimp only
  let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
  let proj : Fin n → (schemePower Y.over n ⟶ Y.over) := fun i =>
    Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
      (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i)
  let pow : schemePower Y.over n ⟶ schemePower Y'.over n :=
    schemePowerLift Y'.over n (fun i => proj i ≫ eO)
  change (schemePowerLift Y'.over n (fun i => f i ≫ eO)).left =
    (schemePowerLift Y.over n f).left ≫ pow.left
  let h := schemePowerLift Y.over n f
  have hfun : (fun i => h ≫ proj i ≫ eO) = fun i => f i ≫ eO := by
    funext i
    rw [← Category.assoc, schemePowerLift_proj Y.over n f i]
  have hmor : h ≫ pow = schemePowerLift Y'.over n (fun i => f i ≫ eO) := by
    calc
      h ≫ pow = h ≫ schemePowerLift Y'.over n (fun i => proj i ≫ eO) := rfl
      _ = schemePowerLift Y'.over n (fun i => h ≫ proj i ≫ eO) :=
        schemePowerLift_comp Y'.over n h (fun i => proj i ≫ eO)
      _ = schemePowerLift Y'.over n (fun i => f i ≫ eO) := by rw [hfun]
  rw [← hmor]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating a marked map at a marking commutes with postcomposition by a target
isomorphism. -/
theorem degreeEvaluationOver_postcomp
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (β' : IntegralSingularHomology 2 (ComplexPoint Y'.over))
    (hβ' : β' = IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (Over.homMk e.hom he : Y.over ⟶ Y'.over)) β)
    (U : Over (Spec (.of ℂ))) (i : Fin n)
    (ξ : letI := degreeStableMapProperty_isClosed Y n β
      ((degreeStableMapProperty Y n β).fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let ξ' : letI := degreeStableMapProperty_isClosed Y' n β'
        ((degreeStableMapProperty Y' n β').fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩ :=
      letI := degreeStableMapProperty_isClosed Y n β
      letI := degreeStableMapProperty_isClosed Y' n β'
      ((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').app ⟨op U⟩).toFunctor.obj ξ
    degreeEvaluationOver Y' n β' U i ξ' =
      degreeEvaluationOver Y n β U i ξ ≫ eO := by
  dsimp only
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  let ξ' : letI := degreeStableMapProperty_isClosed Y' n β'
      ((degreeStableMapProperty Y' n β').fullsubcategory.comp (catULift.{1})).obj ⟨op U⟩ :=
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y' n β'
    ((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').app ⟨op U⟩).toFunctor.obj ξ
  change degreeEvaluationOver Y' n β' U i ξ' =
    degreeEvaluationOver Y n β U i ξ ≫ (Over.homMk e.hom he : Y.over ⟶ Y'.over)
  apply Over.OverMorphism.ext
  change (degreeEvaluationOver Y' n β' U i ξ').left =
    (degreeEvaluationOver Y n β U i ξ).left ≫ e.hom
  rw [degreeEvaluationOver_left Y' n β' U i ξ',
    degreeEvaluationOver_left Y n β U i ξ]
  have hξ' : ξ'.obj =
      (markedMapPostcompApp Y.structureMap Y'.structureMap e he n U).obj ξ.obj := by
    change (((markedMapPostcompDegreeSlice Y Y' e he n β β' hβ').app
      ⟨op U⟩).toFunctor.obj ξ).obj = _
    exact markedMapPostcompDegreeSlice_app_obj_obj Y Y' e he n β β' hβ' ⟨op U⟩ ξ
  rw [hξ']
  rw [markedMapPostcompApp_obj_of_obj Y.structureMap Y'.structureMap e he n U ξ.obj]
  change ξ.obj.of.obj.curve.marking i ≫
      (ξ.obj.of.obj.map ≫
        markedMapPostcompTarget Y.structureMap Y'.structureMap e he U) ≫
        pullback.fst Y'.structureMap U.hom =
    (ξ.obj.of.obj.curve.marking i ≫ ξ.obj.of.obj.map ≫
        pullback.fst Y.structureMap U.hom) ≫ e.hom
  simp only [Category.assoc, markedMapPostcompTarget_fst]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a point of a scheme stack along a scheme morphism postcomposes the
underlying morphism. -/
theorem pt_schemeStackMap_apply {S S' : Scheme.{u}} (φ : S ⟶ S')
    {b : Scheme.{u}} (x : (schemeStack S).toSchPseudofunctor.obj ⟨op b⟩) :
    pt (yoneda.obj S') (((schemeStackMap φ).app ⟨op b⟩).toFunctor.obj x) =
      pt (yoneda.obj S) x ≫ φ := by
  unfold pt
  rw [schemeStackMap_def]
  rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
  rw [CategoryTheory.yoneda_map_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation into the fiber power commutes with target postcomposition along a target
isomorphism. -/
theorem stableMapPostcompMorphism_eval_obj
    (Y Y' : SmoothProjectiveComplexVariety) (e : Y.scheme ≅ Y'.scheme)
    (he : e.hom ≫ Y'.structureMap = Y.structureMap) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over))
    (S : Scheme.{0}) (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj ⟨op S⟩) :
    let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
    let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
    let pow : schemePower Y.over n ⟶ schemePower Y'.over n :=
      schemePowerLift Y'.over n (fun i =>
        (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
          (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) :
            schemePower Y.over n ⟶ Y.over) ≫ eO)
    ((evaluationProductMorphism Y' n β').left.app ⟨op S⟩).toFunctor.obj
        (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x) =
      ((schemeStackMap pow.left).app ⟨op S⟩).toFunctor.obj
        (((evaluationProductMorphism Y n β).left.app ⟨op S⟩).toFunctor.obj x) := by
  dsimp only
  let eO : Y.over ⟶ Y'.over := Over.homMk e.hom he
  let β' : IntegralSingularHomology 2 (ComplexPoint Y'.over) :=
    IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map eO) β
  let pow : schemePower Y.over n ⟶ schemePower Y'.over n :=
    schemePowerLift Y'.over n (fun i =>
      (Over.homMk (WidePullback.π (fun _ : Fin n => Y.over.hom) i)
        (WidePullback.π_arrow (fun _ : Fin n => Y.over.hom) i) :
          schemePower Y.over n ⟶ Y.over) ≫ eO)
  change ((evaluationProductMorphism Y' n β').left.app ⟨op S⟩).toFunctor.obj
      (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op S⟩).toFunctor.obj x) =
    ((schemeStackMap pow.left).app ⟨op S⟩).toFunctor.obj
      (((evaluationProductMorphism Y n β).left.app ⟨op S⟩).toFunctor.obj x)
  letI : (degreeStableMapProperty Y n β).IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y n β
  letI : (degreeStableMapProperty Y' n β').IsClosedUnderMapObj :=
    degreeStableMapProperty_isClosed Y' n β'
  rcases x with ⟨⟨B, q⟩, hB⟩
  change B.left = S at hB
  subst hB
  change ((evaluationProductMorphism Y' n β').left.app ⟨op B.left⟩).toFunctor.obj
      (((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op B.left⟩).toFunctor.obj
        ((inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory)
          B.left B.hom).obj q)) =
    ((schemeStackMap pow.left).app ⟨op B.left⟩).toFunctor.obj
      (((evaluationProductMorphism Y n β).left.app ⟨op B.left⟩).toFunctor.obj
        ((inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory)
          B.left B.hom).obj q))
  apply pt_injective (P := yoneda.obj (schemePower Y'.over n).left) (T := B.left)
  rw [pt_schemeStackMap_apply]
  have hc_inc :
      ((stableMapPostcompMorphism Y Y' e he n β).left.app ⟨op B.left⟩).toFunctor.obj
        ((inclFibre (F := (degreeStableMapProperty Y n β).fullsubcategory)
          B.left B.hom).obj q) =
      (inclFibre (F := (degreeStableMapProperty Y' n β').fullsubcategory)
        B.left B.hom).obj
        (letI := degreeStableMapProperty_isClosed Y n β
         letI := degreeStableMapProperty_isClosed Y' n β'
         ((markedMapPostcompDegreeSlice Y Y' e he n β β' rfl).app ⟨op B⟩).toFunctor.obj q) := by
    rw [stableMapPostcompMorphism_app_obj]
    apply Subtype.ext
    rfl
  rw [hc_inc]
  rw [evaluationProductMorphism_onFamily Y' n β' B.left B.hom
    (letI := degreeStableMapProperty_isClosed Y n β
     letI := degreeStableMapProperty_isClosed Y' n β'
     ((markedMapPostcompDegreeSlice Y Y' e he n β β' rfl).app ⟨op B⟩).toFunctor.obj q)]
  rw [evaluationProductMorphism_onFamily Y n β B.left B.hom q]
  have hf :
      (fun i => degreeEvaluationOver Y' n β' (Over.mk B.hom) i
        (letI := degreeStableMapProperty_isClosed Y n β
         letI := degreeStableMapProperty_isClosed Y' n β'
         ((markedMapPostcompDegreeSlice Y Y' e he n β β' rfl).app
           ⟨op B⟩).toFunctor.obj q)) =
      fun i => degreeEvaluationOver Y n β (Over.mk B.hom) i q ≫ eO := by
    funext i
    exact degreeEvaluationOver_postcomp Y Y' e he n β β' rfl (Over.mk B.hom) i q
  rw [hf]
  exact schemePowerLift_targetIso Y Y' e he n
    (fun i => degreeEvaluationOver Y n β (Over.mk B.hom) i q)

end HodgeAtoms

end

end
