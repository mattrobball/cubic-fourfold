module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.genus_zero_stable_map
public import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.stabilization_pullback_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.degree_evaluation_over_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.slice_cone_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.coherent_slice_inclusion_iso
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.first_mark_stabilization_curve_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.curve_and_fibers.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_family_identification.extension_comparison.representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_lift_with_cells.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.geometry.hom_compatibility.slice_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans.liftUnliftStrongTransAppIso
import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped TensorProduct DirectSum Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false

private lemma curveSquare_L_str
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C0 : Over (Spec (.of ℂ)))
    (η0 : letI := degreeStableMapProperty_isClosed Y m β
      ((degreeStableMapProperty Y m β).fullsubcategory).obj ⟨op C0⟩) :
    letI := degreeStableMapProperty_isClosed Y m β
    let Mn1 := (degreeStableMapProperty Y m β).fullsubcategory
    let yM : (stableMapDMRealization Y m β).X.toSchPseudofunctor.obj ⟨op C0.left⟩ :=
      (inclFibre (F := Mn1) C0.left C0.hom).obj η0
    let Lleft : (schemeStack C0.left).toSchPseudofunctor ⟶
        (stableMapDMRealization Y m β).X.toSchPseudofunctor :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C0.left
        (stableMapDMRealization Y m β).X).inverse.obj yM
    let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
    ∀ (R : Scheme.{0}) (a : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op R⟩),
      (stableMapDMRealization Y m β).str ((Lleft.app ⟨op R⟩).toFunctor.obj a) = hC.str a := by
  letI := degreeStableMapProperty_isClosed Y m β
  intro Mn1 yM Lleft hC R a
  let a' : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C0.left)).obj ⟨op R⟩ := a
  let A : R ⟶ C0.left := pt (yoneda.obj C0.left) (T := R) a'
  have hLapp : (Lleft.app ⟨op R⟩).toFunctor.obj a =
      ((stableMapDMRealization Y m β).X.toSchPseudofunctor.map A.op.toLoc).toFunctor.obj yM := by
    change (Lleft.app ⟨op R⟩).toFunctor.obj a' = _
    rw [show Lleft = Pseudofunctor.yonedaPullbackObj
      (stableMapDMRealization Y m β).X.toSchPseudofunctor C0.left yM from rfl]
    rw [Pseudofunctor.yonedaPullbackObj_app]
    change (Pseudofunctor.yonedaPullbackApp
      (stableMapDMRealization Y m β).X.toSchPseudofunctor C0.left yM ⟨op R⟩).toFunctor.obj
        a' = _
    rfl
  change SliceExtension.g ((Lleft.app ⟨op R⟩).toFunctor.obj a) =
    pt (yoneda.obj (Spec (.of ℂ)))
      (((schemeStackMap C0.hom).app ⟨op R⟩).toFunctor.obj a)
  rw [hLapp]
  change SliceExtension.g (((sliceExtension Mn1).map A.op.toLoc).toFunctor.obj yM) = _
  rw [sliceExtension_map_obj, SliceExtension.pullObj_g]
  have hyMg : SliceExtension.g yM = C0.hom := by
    change SliceExtension.g ((inclFibre (F := Mn1) C0.left C0.hom).obj η0) = C0.hom
    have hobj : (inclFibre (F := Mn1) C0.left C0.hom).obj η0 =
        SliceExtension.mk (F := Mn1) C0.hom η0 := rfl
    rw [hobj]
    exact sliceExtension_g_mk C0.hom η0
  rw [hyMg]
  have ha' : a' =
      (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C0.left) (op R)).symm A := by
    apply (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C0.left) (op R)).injective
    rfl
  have hsm : ((schemeStackMap C0.hom).app ⟨op R⟩).toFunctor.obj a =
      (Pseudofunctor.ofPresheaf.objEquiv.{1}
        (P := yoneda.obj (Spec (.of ℂ))) (op R)).symm (A ≫ C0.hom) := by
    change ((schemeStackMap C0.hom).app ⟨op R⟩).toFunctor.obj a' = _
    rw [ha']
    exact schemeStackMap_app_obj_point C0.hom A
  change A ≫ C0.hom = _
  rw [hsm]
  rfl

private lemma curveSquare_eval_eq
    (Y : SmoothProjectiveComplexVariety) (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (C0 : Over (Spec (.of ℂ)))
    (η0 : letI := degreeStableMapProperty_isClosed Y m β
      ((degreeStableMapProperty Y m β).fullsubcategory).obj ⟨op C0⟩) :
    letI := degreeStableMapProperty_isClosed Y m β
    let Mn1 := (degreeStableMapProperty Y m β).fullsubcategory
    let yM : (stableMapDMRealization Y m β).X.toSchPseudofunctor.obj ⟨op C0.left⟩ :=
      (inclFibre (F := Mn1) C0.left C0.hom).obj η0
    let Lleft : (schemeStack C0.left).toSchPseudofunctor ⟶
        (stableMapDMRealization Y m β).X.toSchPseudofunctor :=
      (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C0.left
        (stableMapDMRealization Y m β).X).inverse.obj yM
    let φ : C0 ⟶ schemePower Y.over m :=
      schemePowerLift Y.over m (fun i => degreeEvaluationOver Y m β C0 i η0)
    Lleft.vcomp (evaluationProductMorphism Y m β).left = schemeStackMap φ.left := by
  letI := degreeStableMapProperty_isClosed Y m β
  intro Mn1 yM Lleft φ
  apply strongTrans_eq_of_pt
  intro R a
  let a' : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C0.left)).obj ⟨op R⟩ := a
  let A : R ⟶ C0.left := pt (yoneda.obj C0.left) (T := R) a'
  have ha' : a' =
      (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C0.left) (op R)).symm A := by
    apply (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C0.left) (op R)).injective
    rfl
  let s : R ⟶ Spec (.of ℂ) := A ≫ C0.hom
  let B : Over (Spec (.of ℂ)) := Over.mk s
  let f₁ : B ⟶ C0 := Over.homMk A (by change A ≫ C0.hom = s; rfl)
  let η' : Mn1.obj ⟨op B⟩ := (Mn1.map f₁.op.toLoc).toFunctor.obj η0
  have hLapp : (Lleft.app ⟨op R⟩).toFunctor.obj a = (inclFibre (F := Mn1) R s).obj η' := by
    have h1 : (Lleft.app ⟨op R⟩).toFunctor.obj a =
        ((stableMapDMRealization Y m β).X.toSchPseudofunctor.map A.op.toLoc).toFunctor.obj yM := by
      change (Lleft.app ⟨op R⟩).toFunctor.obj a' = _
      rw [show Lleft = Pseudofunctor.yonedaPullbackObj
        (stableMapDMRealization Y m β).X.toSchPseudofunctor C0.left yM from rfl]
      rw [Pseudofunctor.yonedaPullbackObj_app]
      change (Pseudofunctor.yonedaPullbackApp
        (stableMapDMRealization Y m β).X.toSchPseudofunctor C0.left yM ⟨op R⟩).toFunctor.obj
          a' = _
      rfl
    rw [h1]
    change ((sliceExtension Mn1).map A.op.toLoc).toFunctor.obj yM =
      (inclFibre (F := Mn1) R s).obj η'
    rw [sliceExtension_map_obj]
    change (SliceExtension.pull A).obj
      ((inclFibre (F := Mn1) C0.left C0.hom).obj η0) =
      (inclFibre (F := Mn1) R s).obj η'
    have hyM : (inclFibre (F := Mn1) C0.left C0.hom).obj η0 =
        SliceExtension.mk (F := Mn1) C0.hom η0 := rfl
    have hη' : (inclFibre (F := Mn1) R s).obj η' =
        SliceExtension.mk (F := Mn1) s η' := rfl
    rw [hyM, hη']
    exact (pullObj_mk (F := Mn1) (Y := B) (w₁ := C0.hom) f₁ η0).symm
  have hEvOn := evaluationProductMorphism_onFamily Y m β R s η'
  have hLpt : pt (yoneda.obj (schemePower Y.over m).left)
      ((((Lleft.vcomp (evaluationProductMorphism Y m β).left).app ⟨op R⟩).toFunctor).obj a) =
      pt (yoneda.obj (schemePower Y.over m).left)
        (((evaluationProductMorphism Y m β).left.app ⟨op R⟩).toFunctor.obj
          ((inclFibre (F := Mn1) R s).obj η')) := by
    change pt (yoneda.obj (schemePower Y.over m).left)
      (((evaluationProductMorphism Y m β).left.app ⟨op R⟩).toFunctor.obj
        ((Lleft.app ⟨op R⟩).toFunctor.obj a)) = _
    rw [hLapp]
  have hEvalPull :
      (fun i : Fin m => degreeEvaluationOver Y m β B i η') =
        (fun i => f₁ ≫ degreeEvaluationOver Y m β C0 i η0) := by
    funext i
    have h := degreeEvaluationOver_pullback (Y := Y) (m := m) (β := β) (f := f₁) (ξ := η0) i
    change degreeEvaluationOver Y m β B i
        ((Mn1.map f₁.op.toLoc).toFunctor.obj η0) =
      f₁ ≫ degreeEvaluationOver Y m β C0 i η0
    exact h
  have hLiftEq :
      (schemePowerLift Y.over m (fun i => degreeEvaluationOver Y m β B i η')).left =
      A ≫ φ.left := by
    rw [hEvalPull]
    have hcomp := congrArg (fun g : B ⟶ schemePower Y.over m => g.left)
      (schemePowerLift_comp Y.over m f₁ (fun i => degreeEvaluationOver Y m β C0 i η0))
    have hleft : (f₁ ≫ schemePowerLift Y.over m
        (fun i => degreeEvaluationOver Y m β C0 i η0)).left =
        A ≫ φ.left := rfl
    exact hcomp.symm.trans hleft
  have hφSpt : pt (yoneda.obj (schemePower Y.over m).left)
      (((schemeStackMap φ.left).app ⟨op R⟩).toFunctor.obj a) = A ≫ φ.left := by
    change pt (yoneda.obj (schemePower Y.over m).left)
      (((schemeStackMap φ.left).app ⟨op R⟩).toFunctor.obj a') = _
    rw [ha', schemeStackMap_app_obj_point φ.left A]
    rfl
  rw [hφSpt]
  calc
    pt (yoneda.obj (schemePower Y.over m).left)
        (((Lleft.vcomp (evaluationProductMorphism Y m β).left).app ⟨op R⟩).toFunctor.obj a)
        = (schemePowerLift Y.over m (fun i => degreeEvaluationOver Y m β B i η')).left := by
          rw [hLpt]
          exact hEvOn
    _ = A ≫ φ.left := hLiftEq

private def curveSquare_iT (T : Over (Spec (.of ℂ))) :
    Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS (Spec (.of ℂ))).comp (schemeStack T.left).toSchPseudofunctor :=
  Pseudofunctor.yonedaPullbackObj.{1}
    ((absS (Spec (.of ℂ))).comp (schemeStack T.left).toSchPseudofunctor) T
    (⟨⟨𝟙 T.left⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩)

set_option backward.isDefEq.respectTransparency false in
private lemma curveSquare_iT_obj (T B : Over (Spec (.of ℂ))) (b : B ⟶ T) :
    ((curveSquare_iT T).app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ = ⟨⟨b.left⟩⟩ := by
  change ((Pseudofunctor.yonedaPullbackObj.{1}
      ((absS (Spec (.of ℂ))).comp (schemeStack T.left).toSchPseudofunctor) T
      (⟨⟨𝟙 T.left⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩)).app
        ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ = ⟨⟨b.left⟩⟩
  rw [Pseudofunctor.yonedaPullbackObj_app,
    Pseudofunctor.yonedaPullbackApp_toFunctor_obj]
  change (⟨⟨b.left ≫ 𝟙 T.left⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op B.left⟩) =
    ⟨⟨b.left⟩⟩
  rw [Category.comp_id]

private def curveSquare_ip
    {F : LocallyDiscrete (Over (Spec (.of ℂ)))ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    {iB : F ⟶ (absS (Spec (.of ℂ))).comp (sliceExtension F)}
    (hB : IsSliceInclusion.{1, 0, 0, 1} F iB)
    (T : Over (Spec (.of ℂ)))
    (fL : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F)
    (ξ0 : F.obj ⟨op T⟩)
    (hx0_mk : (fL.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 T.left⟩⟩ =
      SliceExtension.mk (F := F) T.hom ξ0)
    (cl0 : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F.comp catULift.{1})
    (atId0 : (cl0.app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} ⟨⟨𝟙 T⟩⟩) ≅
      ULiftHom.objUp.{1, 1} ξ0) :
    curveSquare_iT T ≫ (absS (Spec (.of ℂ))).whiskerLeft fL ≅
      unliftStrongTrans.{1} cl0 ≫ iB := by
  let abs := absS (Spec (.of ℂ))
  let p0 : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶ F := unliftStrongTrans.{1} cl0
  let atIdDown : (show F.obj ⟨op T⟩ from
      ULiftHom.objDown.{1, 1} ((cl0.app ⟨op T⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} ⟨⟨𝟙 T⟩⟩))) ≅ ξ0 :=
    { hom := atId0.hom.down
      inv := atId0.inv.down
      hom_inv_id := congrArg ULift.down atId0.hom_inv_id
      inv_hom_id := congrArg ULift.down atId0.inv_hom_id }
  let p0AtId : ξ0 ≅ (p0.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ :=
    atIdDown.symm ≪≫ eqToIso (unliftStrongTrans_app_obj cl0 ⟨op T⟩ ⟨⟨𝟙 T⟩⟩).symm
  have hEvL : (Pseudofunctor.yonedaEvaluation.{1} (abs.comp (sliceExtension F)) T).obj
        (curveSquare_iT T ≫ abs.whiskerLeft fL) =
      (inclFibre (F := F) T.left T.hom).obj ξ0 := by
    change (fL.app ⟨op T.left⟩).toFunctor.obj (((curveSquare_iT T).app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = _
    rw [curveSquare_iT_obj T T (𝟙 T)]
    exact hx0_mk
  let ε : (Pseudofunctor.yonedaEvaluation.{1} (abs.comp (sliceExtension F)) T).obj
        (curveSquare_iT T ≫ abs.whiskerLeft fL) ≅
      (Pseudofunctor.yonedaEvaluation.{1} (abs.comp (sliceExtension F)) T).obj (p0 ≫ iB) :=
    eqToIso hEvL ≪≫
      (inclFibre (F := F) T.left T.hom).mapIso p0AtId ≪≫
      eqToIso (congrArg (fun E => E.obj ((p0.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))
        (hB.choose T).symm)
  exact (Pseudofunctor.yonedaEquiv.{1} (abs.comp (sliceExtension F)) T).fullyFaithfulFunctor.preimageIso ε

private lemma hst_abstract {X Y Z : Type*} [Category* X] [Category* Y] [Category* Z]
    (F₁ : X ⥤ Z) (F₂ : Y ⥤ Z)
    {x₀ x₁ x₂ : X} {y₀ y₁ y₂ : Y}
    (hx : x₀ = x₁) (hy : y₀ = y₁) (s : x₁ ≅ x₂) (t : y₁ ≅ y₂)
    (m : F₁.obj x₂ ⟶ F₂.obj y₂) :
    F₁.map (eqToHom hx ≫ s.hom) ≫ m =
      (eqToHom (congrArg F₁.obj hx) ≫ (F₁.map s.hom ≫ m ≫ F₂.map t.inv) ≫
        eqToHom (congrArg F₂.obj hy.symm)) ≫ F₂.map (eqToHom hy ≫ t.hom) := by
  subst hx
  subst hy
  simp [← F₂.map_comp]

private def strongTransIso_app_obj {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{0, 1}}
    {η θ : F ⟶ G} (e : η ≅ θ) (b : B) (x : F.obj b) :
    (η.app b).toFunctor.obj x ≅ (θ.app b).toFunctor.obj x where
  hom := (e.hom.as.app b).toNatTrans.app x
  inv := (e.inv.as.app b).toNatTrans.app x
  hom_inv_id := congrArg (fun τ => τ.toNatTrans.app x)
    (congrArg (fun m => m.as.app b) e.hom_inv_id)
  inv_hom_id := congrArg (fun τ => τ.toNatTrans.app x)
    (congrArg (fun m => m.as.app b) e.inv_hom_id)

private lemma exists_yonedaEquiv_iso {S : Scheme.{0}} {X : StackInGroupoids.{0}}
    {A B : (schemeStack S).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : (A.app ⟨op S⟩).toFunctor.obj
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) ≅
      (B.app ⟨op S⟩).toFunctor.obj
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩)) :
    ∃ θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := X.toSchPseudofunctor)) A B,
      (θ.hom.as.app ⟨op S⟩).toNatTrans.app
        (⟨⟨𝟙 S⟩⟩ : (schemeStack S).toSchPseudofunctor.obj ⟨op S⟩) = h.hom :=
  ⟨(StackInGroupoids.yonedaEquiv S X).fullyFaithfulFunctor.preimageIso h,
    (StackInGroupoids.yonedaEquiv S X).fullyFaithfulFunctor.map_preimage h.hom⟩

private lemma coherent_slice_iso_of_eq {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hGG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hGS : G.IsStack (Scheme.fppfTopology.over S))
    {M' M : StackOver S}
    (hM' : M' = StackOver.ofSlice G hGG hGS) (hM : M = StackOver.ofSlice F hFG hFS)
    (h₁ : M'.X.toSchPseudofunctor = sliceExtension G)
    (h₂ : M.X.toSchPseudofunctor = sliceExtension F)
    {iG : G ⟶ (absS S).comp (sliceExtension G)}
    {iF : F ⟶ (absS S).comp (sliceExtension F)}
    (hG : IsSliceInclusion.{1, 0, 0, 1} G iG) (hF : IsSliceInclusion.{1, 0, 0, 1} F iF)
    (q : G ⟶ F) (g : StackOver.Hom M' M) (h : IsCoherentSliceComparison h₁ h₂ q g.left) :
    Nonempty (iG ≫ (absS S).whiskerLeft (show sliceExtension G ⟶ sliceExtension F from
      (hM ▸ hM' ▸ g).left) ≅ q ≫ iF) := by
  subst hM'
  subst hM
  exact IsCoherentSliceComparison.nonempty_sliceInclusion_iso hG hF q g.left h

private lemma curveSquare_lift_isEquiv
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (T C0 : Over S) (π : C0 ⟶ T)
    (p0 : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶ F) (q0 : G ⟶ F)
    {iB : F ⟶ (absS S).comp (sliceExtension F)}
    {iC : G ⟶ (absS S).comp (sliceExtension G)}
    (hB : IsSliceInclusion.{1, 0, 0, 1} F iB) (hC_inc : IsSliceInclusion.{1, 0, 0, 1} G iC)
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    (hT_obj : ∀ (B : Over S) (b : B ⟶ T), (iT.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ = ⟨⟨b.left⟩⟩)
    (fL : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F)
    (gL : sliceExtension G ⟶ sliceExtension F)
    (ip : iT ≫ (absS S).whiskerLeft fL ≅ p0 ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft gL ≅ q0 ≫ iB)
    (hf : ∀ (R : Scheme.{0}) (b : R ⟶ T.left),
      SliceExtension.g ((fL.app ⟨op R⟩).toFunctor.obj ⟨⟨b⟩⟩) = b ≫ T.hom)
    (hg : ∀ (R : Scheme.{0}) (y : (totalProj G).Fiber R),
      SliceExtension.g ((gL.app ⟨op R⟩).toFunctor.obj y) = SliceExtension.g y)
    (w : (TauCeti.Stack.twoFiberProduct.{1, 0} p0 q0).obj ⟨op C0⟩)
    (hw : ∀ B : Over S,
      ((Pseudofunctor.yonedaPullbackObj.{1}
        (TauCeti.Stack.twoFiberProduct.{1, 0} p0 q0) C0 w).app ⟨op B⟩).toFunctor.IsEquivalence)
    (πSL : (schemeStack C0.left).toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor)
    (hπS : πSL = schemeStackMap π.left)
    (LL : (schemeStack C0.left).toSchPseudofunctor ⟶ sliceExtension G)
    (s : (πSL.app ⟨op C0.left⟩).toFunctor.obj ⟨⟨𝟙 C0.left⟩⟩ ≅ (iT.app ⟨op C0⟩).toFunctor.obj w.fst)
    (t : (LL.app ⟨op C0.left⟩).toFunctor.obj ⟨⟨𝟙 C0.left⟩⟩ ≅ (iC.app ⟨op C0⟩).toFunctor.obj w.snd)
    (θ : @Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := (schemeStack C0.left).toSchPseudofunctor)
          (G := sliceExtension F))
        (Pseudofunctor.StrongTrans.vcomp πSL fL)
        (Pseudofunctor.StrongTrans.vcomp LL gL))
    (hθ_app : (θ.hom.as.app ⟨op C0.left⟩).toNatTrans.app
        (⟨⟨𝟙 C0.left⟩⟩ : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op C0.left⟩) =
      (fL.app ⟨op C0.left⟩).toFunctor.map s.hom ≫
        (((ip.hom.as.app ⟨op C0⟩).toNatTrans.app w.fst ≫
          (iB.app ⟨op C0⟩).toFunctor.map w.iso.hom ≫
          (iq.inv.as.app ⟨op C0⟩).toNatTrans.app w.snd) ≫
        (gL.app ⟨op C0.left⟩).toFunctor.map t.inv))
    (R : Scheme.{0}) :
    ((twoFibreProductLift.{0, 1} fL gL πSL LL θ).app ⟨op R⟩).toFunctor.IsEquivalence := by
  let idC : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op C0.left⟩ := ⟨⟨𝟙 C0.left⟩⟩
  let P := twoFibreProductLift.{0, 1} fL gL πSL LL θ
  have hfst : ∀ (R' : Scheme.{0}) (a : R' ⟶ C0.left),
      ((P.app ⟨op R'⟩).toFunctor.obj ⟨⟨a⟩⟩).fst = ⟨⟨a ≫ π.left⟩⟩ := by
    intro R' a
    exact (twoFibreProductLift_app_obj_fst fL gL πSL LL θ ⟨op R'⟩ ⟨⟨a⟩⟩).trans
      (by rw [hπS]; exact schemeStackMap_app_obj_point π.left a)
  have hPfst : ((P.app ⟨op C0.left⟩).toFunctor.obj idC).fst =
      (πSL.app ⟨op C0.left⟩).toFunctor.obj idC :=
    twoFibreProductLift_app_obj_fst fL gL πSL LL θ ⟨op C0.left⟩ idC
  have hPsnd : ((P.app ⟨op C0.left⟩).toFunctor.obj idC).snd =
      (LL.app ⟨op C0.left⟩).toFunctor.obj idC :=
    twoFibreProductLift_app_obj_snd fL gL πSL LL θ ⟨op C0.left⟩ idC
  let sP : ((P.app ⟨op C0.left⟩).toFunctor.obj idC).fst ≅
      (iT.app ⟨op C0⟩).toFunctor.obj w.fst :=
    eqToIso hPfst ≪≫ s
  let tP : ((P.app ⟨op C0.left⟩).toFunctor.obj idC).snd ≅ (iC.app ⟨op C0⟩).toFunctor.obj w.snd :=
    eqToIso hPsnd ≪≫ t
  have hst : (fL.app ⟨op C0.left⟩).toFunctor.map sP.hom ≫
      (ip.hom.as.app ⟨op C0⟩).toNatTrans.app w.fst ≫
      (iB.app ⟨op C0⟩).toFunctor.map w.iso.hom ≫
      (iq.inv.as.app ⟨op C0⟩).toNatTrans.app w.snd =
    ((P.app ⟨op C0.left⟩).toFunctor.obj idC).iso.hom ≫
      (gL.app ⟨op C0.left⟩).toFunctor.map tP.hom := by
    have hiso := twoFibreProductLift_app_obj_iso_hom fL gL πSL LL θ ⟨op C0.left⟩ idC
    rw [hiso, hθ_app]
    exact hst_abstract (fL.app ⟨op C0.left⟩).toFunctor (gL.app ⟨op C0.left⟩).toFunctor
      hPfst hPsnd s t
      ((ip.hom.as.app ⟨op C0⟩).toNatTrans.app w.fst ≫
        (iB.app ⟨op C0⟩).toFunctor.map w.iso.hom ≫
        (iq.inv.as.app ⟨op C0⟩).toNatTrans.app w.snd)
  exact isEquivalence_of_slice_universal T C0 p0 q0 hB hC_inc iT hT_obj
    fL gL ip iq hf hg w hw P π hfst sP tP hst R

private theorem curveSquare_exists_theta_equiv
    {S : Scheme.{0}}
    {F G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hGG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩))
    (hGS : G.IsStack (Scheme.fppfTopology.over S))
    {M M' : StackOver S}
    (hM : M = StackOver.ofSlice F hFG hFS)
    (hM' : M' = StackOver.ofSlice G hGG hGS)
    (T C0 : Over S) (π : C0 ⟶ T)
    (p0 : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶ F) (q0 : G ⟶ F)
    {iB : F ⟶ (absS S).comp (sliceExtension F)}
    {iC : G ⟶ (absS S).comp (sliceExtension G)}
    (hB : IsSliceInclusion.{1, 0, 0, 1} F iB) (hC_inc : IsSliceInclusion.{1, 0, 0, 1} G iC)
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    (hT_obj : ∀ (B : Over S) (b : B ⟶ T), (iT.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ = ⟨⟨b.left⟩⟩)
    (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩ M)
    (g : StackOver.Hom M' M)
    (ip : iT ≫ (absS S).whiskerLeft (show (schemeStack T.left).toSchPseudofunctor ⟶
      sliceExtension F from (hM ▸ f).left) ≅ p0 ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft (show sliceExtension G ⟶
      sliceExtension F from (hM ▸ hM' ▸ g).left) ≅ q0 ≫ iB)
    (w : (TauCeti.Stack.twoFiberProduct.{1, 0} p0 q0).obj ⟨op C0⟩)
    (hw : ∀ B : Over S,
      ((Pseudofunctor.yonedaPullbackObj.{1}
        (TauCeti.Stack.twoFiberProduct.{1, 0} p0 q0) C0 w).app ⟨op B⟩).toFunctor.IsEquivalence)
    (hwfst : w.fst = (⟨⟨π⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op C0⟩))
    (πS : StackOver.Hom ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
      ⟨schemeStack T.left, schemeStackMap T.hom⟩)
    (hπS : πS.left = schemeStackMap π.left)
    (L : StackOver.Hom ⟨schemeStack C0.left, schemeStackMap C0.hom⟩ M')
    (hLval : ((hM' ▸ L).left.app ⟨op C0.left⟩).toFunctor.obj
        (⟨⟨𝟙 C0.left⟩⟩ : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op C0.left⟩) ≅
      (inclFibre (F := G) C0.left C0.hom).obj w.snd) :
    let hC : StackOver S := ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
    ∃ θ : @Iso _
        (Pseudofunctor.StrongTrans.homCategory (F := hC.X.toSchPseudofunctor)
          (G := M.X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
        (Pseudofunctor.StrongTrans.vcomp L.left g.left),
      (StackOver.twoFibreProductLiftWithCells f g πS L θ).1.left.IsFiberwiseEquiv := by
  subst hM
  subst hM'
  intro hC
  let M := StackOver.ofSlice F hFG hFS
  have hf : ∀ (R : Scheme.{0}) (b : R ⟶ T.left),
      SliceExtension.g ((f.left.app ⟨op R⟩).toFunctor.obj ⟨⟨b⟩⟩) = b ≫ T.hom := by
    intro R b
    have hstr := StackOver.Hom.str_app f R (⟨⟨b⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩)
    have hsm : ((schemeStackMap T.hom).app ⟨op R⟩).toFunctor.obj
          (⟨⟨b⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩) =
        (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj S) (op R)).symm (b ≫ T.hom) :=
      schemeStackMap_app_obj_point T.hom b
    change M.str ((f.left.app ⟨op R⟩).toFunctor.obj ⟨⟨b⟩⟩) = b ≫ T.hom
    rw [hstr]
    change pt (yoneda.obj S) (((schemeStackMap T.hom).app ⟨op R⟩).toFunctor.obj ⟨⟨b⟩⟩) = b ≫ T.hom
    rw [hsm]
    rfl
  have hg : ∀ (R : Scheme.{0}) (y : (totalProj G).Fiber R),
      SliceExtension.g ((g.left.app ⟨op R⟩).toFunctor.obj y) = SliceExtension.g y := by
    intro R y
    exact StackOver.Hom.str_app g R y
  let idC : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op C0.left⟩ := ⟨⟨𝟙 C0.left⟩⟩
  have hs_eq : (πS.left.app ⟨op C0.left⟩).toFunctor.obj idC =
      (iT.app ⟨op C0⟩).toFunctor.obj w.fst := by
    have h1 : (πS.left.app ⟨op C0.left⟩).toFunctor.obj idC = ⟨⟨π.left⟩⟩ := by
      rw [hπS]
      change ((schemeStackMap π.left).app ⟨op C0.left⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj C0.left) (op C0.left)).symm (𝟙 C0.left)) = _
      rw [schemeStackMap_app_obj_point (b := op C0.left) π.left (𝟙 C0.left), Category.id_comp]
      rfl
    rw [h1, hwfst, hT_obj C0 π]
  let s : (πS.left.app ⟨op C0.left⟩).toFunctor.obj idC ≅
      (iT.app ⟨op C0⟩).toFunctor.obj w.fst :=
    eqToIso hs_eq
  let t : (L.left.app ⟨op C0.left⟩).toFunctor.obj idC ≅ (iC.app ⟨op C0⟩).toFunctor.obj w.snd :=
    hLval ≪≫ eqToIso (congrArg (fun E => E.obj w.snd) (hC_inc.choose C0).symm)
  let mid : (f.left.app ⟨op C0.left⟩).toFunctor.obj ((iT.app ⟨op C0⟩).toFunctor.obj w.fst) ≅
      (g.left.app ⟨op C0.left⟩).toFunctor.obj ((iC.app ⟨op C0⟩).toFunctor.obj w.snd) :=
    strongTransIso_app_obj ip ⟨op C0⟩ w.fst ≪≫
      (iB.app ⟨op C0⟩).toFunctor.mapIso w.iso ≪≫
      (strongTransIso_app_obj iq ⟨op C0⟩ w.snd).symm
  let hα : ((Pseudofunctor.StrongTrans.vcomp πS.left f.left).app ⟨op C0.left⟩).toFunctor.obj idC ≅
      ((Pseudofunctor.StrongTrans.vcomp L.left g.left).app ⟨op C0.left⟩).toFunctor.obj idC :=
    (f.left.app ⟨op C0.left⟩).toFunctor.mapIso s ≪≫ mid ≪≫
      ((g.left.app ⟨op C0.left⟩).toFunctor.mapIso t).symm
  obtain ⟨θ, hθ_app⟩ := exists_yonedaEquiv_iso (X := M.X) hα
  refine ⟨θ, ?_⟩
  rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
  have hLft := StackOver.twoFibreProductLiftWithCells_left f g πS L θ
  rw [hLft]
  intro R
  exact curveSquare_lift_isEquiv T C0 π p0 q0 hB hC_inc iT hT_obj f.left g.left ip iq
    hf hg w hw πS.left hπS L.left s t θ hθ_app R

private lemma curveSquare_extract_xi
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ)))
    (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩
      (stableMapDMRealization Y n β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    let F := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ ξ0 : F.obj ⟨op T⟩,
      (StackInGroupoids.yonedaEquiv T.left (stableMapDMRealization Y n β).X).functor.obj f.left =
        SliceExtension.mk (F := F) T.hom ξ0 := by
  letI := degreeStableMapProperty_isClosed Y n β
  intro F
  let hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
  let hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
  let M := stableMapDMRealization Y n β
  let x0 : (StackOver.ofSlice F hG hS).X.toSchPseudofunctor.obj ⟨op T.left⟩ :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv T.left M.X).functor.obj f.left
  let x : (totalProj F).Fiber T.left := x0
  have hgx : SliceExtension.g x = T.hom := by
    let idPoint : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩ :=
      ULiftHom.objUp.{1, 0} ⟨⟨𝟙 T.left⟩⟩
    have hpt : idPoint =
        (Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T.left) (op T.left)).symm
          (𝟙 T.left) := rfl
    have hx0 : x0 = (f.left.app ⟨op T.left⟩).toFunctor.obj
        ((Pseudofunctor.ofPresheaf.objEquiv.{1} (P := yoneda.obj T.left) (op T.left)).symm
          (𝟙 T.left)) := rfl
    have hstr := StackOver.Hom.str_app f T.left idPoint
    have hMstr : M.str x0 =
        (⟨schemeStack T.left, schemeStackMap T.hom⟩ : StackOver (Spec (.of ℂ))).str idPoint := by
      rw [hx0, ← hpt]
      exact hstr
    have hg_eq : SliceExtension.g x0 = M.str x0 := rfl
    rw [show SliceExtension.g x = SliceExtension.g x0 from rfl, hg_eq, hMstr]
    change pt (yoneda.obj (Spec (.of ℂ)))
      (((schemeStackMap T.hom).app ⟨op T.left⟩).toFunctor.obj idPoint) = T.hom
    rw [schemeStackMap_def]
    rfl
  have hbaseT : x.1.base = T := by
    rw [SliceExtension.base_eq x, hgx]
    rfl
  let ξ0 : F.obj ⟨op T⟩ := hbaseT ▸ x.1.fiber
  refine ⟨ξ0, ?_⟩
  let ν : F.obj ⟨op (Over.mk (SliceExtension.g x))⟩ :=
    (SliceExtension.base_eq x).symm ▸ x.1.fiber
  have hcast : ξ0 = (show F.obj ⟨op T⟩ from
      (show F.obj ⟨op (Over.mk T.hom)⟩ from hgx ▸ ν)) := by
    apply eq_of_heq
    let P : Over (Spec (.of ℂ)) → Type _ := fun B => F.obj ⟨op B⟩
    have h1 := eqRec_heq (φ := P) hbaseT x.1.fiber
    have h2 := eqRec_heq
      (φ := fun h : T.left ⟶ Spec (.of ℂ) => F.obj ⟨op (Over.mk h)⟩) hgx ν
    have h3 := eqRec_heq (φ := P) (SliceExtension.base_eq x) x.1.fiber
    exact h1.trans (h2.trans h3).symm
  have h := (SliceExtension.mk_eta' x hgx).symm
  change x0 = _
  rw [show x0 = x from rfl, h]
  exact congrArg (SliceExtension.mk (F := F) T.hom) hcast.symm

private lemma curveSquare_coord0
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) (C0 : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let act : ActualStabilizationData Y n β hβ :=
      (actualStabilizationStableRange Y n β (Or.inl hβ)).2
    let eFirst := act.val.2.2.1
    ∀ (η0 : Mn1.obj ⟨op C0⟩)
      (xSnd : (tautologicalCurve Y n β).1.obj ⟨op C0⟩)
      (_ηIso : (eFirst.app ⟨op C0⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} η0) ≅ xSnd)
      (_hev0 : eFirst ≫ (universalCurveEvaluationsAndForgetting Y n β).2.1 ≅
        (universalCurveEvaluationsAndForgetting Y (n + 1) β).2.2.2.1 0),
      (schemePowerLift Y.over (n + 1)
          (fun i => degreeEvaluationOver Y (n + 1) β C0 i η0)).left ≫
          WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0 =
        pt (yoneda.obj Y.scheme) (T := C0.left)
          (ULiftHom.objDown.{1, 1}
            (((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj xSnd)) := by
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn1 act eFirst η0 xSnd ηIso hev0
  let η : (Mn1.comp catULift.{1}).obj ⟨op C0⟩ := ULiftHom.objUp.{1, 1} η0
  change (WidePullback.lift C0.hom
      (fun i => (degreeEvaluationOver Y (n + 1) β C0 i η0).left)
      (fun i => Over.w (degreeEvaluationOver Y (n + 1) β C0 i η0))) ≫
      WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0 = _
  rw [WidePullback.lift_π]
  let zEval : (universalTargetCodomain Y).obj ⟨op C0⟩ :=
    ((evaluationMorphisms Y (n + 1) β 0).app ⟨op C0⟩).toFunctor.obj η
  let zE : (universalTargetCodomain Y).obj ⟨op C0⟩ :=
    ((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj
      (((eFirst.app ⟨op C0⟩).toFunctor).obj η)
  let zFn : (universalTargetCodomain Y).obj ⟨op C0⟩ :=
    ((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj xSnd
  have hptEq : ∀ {z z' : (universalTargetCodomain Y).obj ⟨op C0⟩} (m : z ⟶ z'),
      pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} z) =
        pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} z') := by
    intro z z' m
    exact Pseudofunctor.ofPresheaf.eq_of_hom m.down
  have hdegEval : (degreeEvaluationOver Y (n + 1) β C0 0 η0).left =
      pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} zEval) := by
    change (degreeEvaluationOver Y (n + 1) β C0 0 η).left = _
    rw [degreeEvaluationOver_left_eq_eval]
    rfl
  have h1 : pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} zEval) =
      pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} zE) :=
    (hptEq ((hev0.hom.as.app ⟨op C0⟩).toNatTrans.app η)).symm
  have h2 : pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} zE) =
      pt (yoneda.obj Y.scheme) (ULiftHom.objDown.{1, 1} zFn) :=
    hptEq ((((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.mapIso ηIso).hom)
  exact hdegEval.trans (h1.trans h2)

private lemma curveSquare_diag_transport
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (T : Over (Spec (.of ℂ))) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    ∀ (ξ0 : Mn.obj ⟨op T⟩),
      let C0 : Over (Spec (.of ℂ)) := Over.mk (ξ0.obj.of.obj.curve.toBase ≫ T.hom)
      ∀ (η0 : Mn1.obj ⟨op C0⟩) (π b : C0 ⟶ T) (_hb : b = π)
        (qObj : Mn.obj ⟨op C0⟩)
        (y xSnd : (tautologicalCurve Y n β).1.obj ⟨op C0⟩) (_hx2 : xSnd = y)
        (iso1 : ((tautologicalCurve Y n β).2.app ⟨op C0⟩).toFunctor.obj y ≅
          ULiftHom.objUp.{1, 1} qObj)
        (iso2 : ((tautologicalCurve Y n β).2.app ⟨op C0⟩).toFunctor.obj xSnd ≅
          ((Mn.comp catULift.{1}).map b.op.toLoc).toFunctor.obj (ULiftHom.objUp.{1, 1} ξ0))
        (rC : η0.obj.of.obj.curve.total ⟶ qObj.obj.of.obj.curve.total),
        yoneda.preimage (y.snd.val.section_.hom ≫ y.iso.inv.hom.iso.hom.1.left.hom) ≫
            iso1.hom.down.hom.iso.hom.hom.curve.hom =
          η0.obj.of.obj.curve.marking 0 ≫ rC →
        𝟙 C0.left =
          yoneda.preimage (xSnd.snd.val.section_.hom ≫ xSnd.iso.inv.hom.iso.hom.1.left.hom) ≫
            iso2.hom.down.hom.iso.hom.hom.curve.hom ≫
            pullback.fst ξ0.obj.of.obj.curve.toBase b.left →
        ∃ ψ : qObj ≅ (Mn.map π.op.toLoc).toFunctor.obj ξ0,
          η0.obj.of.obj.curve.marking 0 ≫ rC ≫ ψ.hom.hom.iso.hom.hom.curve.hom ≫
            pullback.fst ξ0.obj.of.obj.curve.toBase π.left = 𝟙 C0.left := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  intro Mn Mn1 ξ0 C0 η0 π b hb qObj y xSnd hx2 iso1 iso2 rC hsec hval
  subst hx2
  subst hb
  let ψUp := iso1.symm ≪≫ iso2
  let ψ : qObj ≅ (Mn.map b.op.toLoc).toFunctor.obj ξ0 :=
    { hom := ψUp.hom.down
      inv := ψUp.inv.down
      hom_inv_id := congrArg ULift.down ψUp.hom_inv_id
      inv_hom_id := congrArg ULift.down ψUp.inv_hom_id }
  refine ⟨ψ, ?_⟩
  let sec : C0.left ⟶ xSnd.fst.obj.of.obj.curve.total :=
    yoneda.preimage (xSnd.snd.val.section_.hom ≫ xSnd.iso.inv.hom.iso.hom.1.left.hom)
  let f1 : xSnd.fst.obj.of.obj.curve.total ⟶ qObj.obj.of.obj.curve.total :=
    iso1.hom.down.hom.iso.hom.hom.curve.hom
  let g1 : qObj.obj.of.obj.curve.total ⟶ xSnd.fst.obj.of.obj.curve.total :=
    iso1.inv.down.hom.iso.hom.hom.curve.hom
  let f2 : xSnd.fst.obj.of.obj.curve.total ⟶ pullback ξ0.obj.of.obj.curve.toBase b.left :=
    iso2.hom.down.hom.iso.hom.hom.curve.hom
  have hid : f1 ≫ g1 = 𝟙 _ :=
    congrArg (fun m => m.down.hom.iso.hom.hom.curve.hom) iso1.hom_inv_id
  change sec ≫ f1 = η0.obj.of.obj.curve.marking 0 ≫ rC at hsec
  change 𝟙 C0.left = sec ≫ f2 ≫ pullback.fst ξ0.obj.of.obj.curve.toBase b.left at hval
  change η0.obj.of.obj.curve.marking 0 ≫ rC ≫ (g1 ≫ f2) ≫
      pullback.fst ξ0.obj.of.obj.curve.toBase b.left = 𝟙 C0.left
  rw [← Category.assoc (η0.obj.of.obj.curve.marking 0), ← hsec, Category.assoc,
    ← Category.assoc f1, ← Category.assoc f1, hid, Category.id_comp, ← hval]

/-- Stable-range curve-square construction for first-marking stabilization, producing the
classified family `ξ0`, the 2-Cartesian lift `(πS, L, θ)` over its total curve `C0`,
the slice-image identification at the identity of `C0`, the target-map evaluation at `eFirst(η0)`,
and the isomorphism identifying the stabilized family with the pullback of `ξ0` sending the
zeroth marking to the diagonal. -/
theorem stabilizationPullback_curveSquare_stableRange
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n) (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
    (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩
      (stableMapDMRealization Y n β)) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n + 1) β
    let Mn := (degreeStableMapProperty Y n β).fullsubcategory
    let Mn1 := (degreeStableMapProperty Y (n + 1) β).fullsubcategory
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let g := d.2.1
    ∃ ξ0 : Mn.obj ⟨op T⟩,
      let C0 : Over (Spec (.of ℂ)) := Over.mk (ξ0.obj.of.obj.curve.toBase ≫ T.hom)
      let π : C0 ⟶ T := Over.homMk ξ0.obj.of.obj.curve.toBase rfl
      let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
      let hT : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
      ∃ (πS : StackOver.Hom hC hT)
        (L : StackOver.Hom hC (stableMapDMRealization Y (n + 1) β))
        (η0 : Mn1.obj ⟨op C0⟩)
        (θ : @Iso _
          (Pseudofunctor.StrongTrans.homCategory (F := hC.X.toSchPseudofunctor)
            (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
          (Pseudofunctor.StrongTrans.vcomp L.left g.left)),
        πS.left = schemeStackMap π.left ∧
        L.left = (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C0.left
          (stableMapDMRealization Y (n + 1) β).X).inverse.obj
            ((inclFibre (F := Mn1) C0.left C0.hom).obj η0) ∧
        (StackOver.twoFibreProductLiftWithCells f g πS L θ).1.left.IsFiberwiseEquiv ∧
        Nonempty ((L.left.app ⟨op C0.left⟩).toFunctor.obj ⟨⟨𝟙 C0.left⟩⟩ ≅
          SliceExtension.mk (F := Mn1) C0.hom η0) ∧
        pt (yoneda.obj Y.scheme) (T := C0.left)
            (ULiftHom.objDown.{1, 1}
              (((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj
                ((d.2.2.1.app ⟨op C0⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} η0)))) =
          ξ0.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom ∧
        ∃ ψ : ((d.1.app ⟨op C0⟩).toFunctor.obj η0) ≅
            (Mn.map π.op.toLoc).toFunctor.obj ξ0,
          η0.obj.of.obj.curve.marking 0 ≫ d.2.2.2 C0 η0 ≫
            ψ.hom.hom.iso.hom.hom.curve.hom ≫
            pullback.fst ξ0.obj.of.obj.curve.toBase π.left = 𝟙 C0.left := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  intro F Mn1 d g
  let hG := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β
  let hS := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β
  let hG1 := HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y (n + 1) β
  let hS1 := HilbertGraph.homologicalDegreeComponent_isStack.{0} Y (n + 1) β
  obtain ⟨ξ0, hx0_mk⟩ := curveSquare_extract_xi Y n β T f
  let C0 : Over (Spec (.of ℂ)) := Over.mk (ξ0.obj.of.obj.curve.toBase ≫ T.hom)
  let U := tautologicalCurve Y n β
  obtain ⟨cl, atId, e, hEq, hA, _, _, _⟩ :=
    universalFamilyIdentification.{0, 0, 0, 0, 0} (Y := Y) (n := n) (β := β)
  let cl0 : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F.comp catULift.{1} :=
    cl T ξ0
  let p0 : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶ F :=
    unliftStrongTrans.{1} cl0
  let cIso : cl0 ≅ liftStrongTrans.{1} p0 :=
    Pseudofunctor.StrongTrans.isoMk
      (liftUnliftStrongTransAppIso cl0)
      (fun {a b} k => liftUnliftStrongTransAppIso_naturality cl0 k)
  obtain ⟨hCoh, hEquivFirst, ⟨θe, hSection⟩, _⟩ :=
    actualStabilizationStableRange_curve_and_fibers Y n β hStable
  let eFirst := d.2.2.1
  obtain ⟨w, hw, xP, hx1, hx2, hy⟩ :=
    exists_universal_slice_cone T C0 p0 d.1 cl0 U.2 eFirst θe cIso
      hEquivFirst (e T ξ0) (fun B => hEq T B ξ0)
  let valx : C0 ⟶ C0 :=
    pt (yoneda.obj C0) (T := C0)
      (ULiftHom.objDown.{1, 1} (((e T ξ0).app ⟨op C0⟩).toFunctor.obj xP))
  have harrow : valx = 𝟙 C0 := by
    have hcongr : valx =
        pt (yoneda.obj C0) (T := C0) (ULiftHom.objDown.{1, 1} (ULiftHom.objUp.{1, 1} ⟨⟨𝟙 C0⟩⟩)) :=
      congrArg (fun z => pt (yoneda.obj C0) (T := C0) (ULiftHom.objDown.{1, 1} z)) hy
    rw [hcongr]
    rfl
  let bT : C0 ⟶ T := pt (yoneda.obj T) (T := C0) (ULiftHom.objDown.{1, 1} xP.fst)
  have hb_left : bT.left = ξ0.obj.of.obj.curve.toBase := by
    have h : valx.left ≫ ξ0.obj.of.obj.curve.toBase = bT.left := (hA T C0 ξ0 xP).1
    change valx.left ≫ ξ0.obj.of.obj.curve.toBase = bT.left at h
    rw [harrow, CategoryTheory.Over.id_left, Category.id_comp] at h
    exact h.symm
  let π : C0 ⟶ T := Over.homMk ξ0.obj.of.obj.curve.toBase rfl
  have hb : bT = π := CategoryTheory.Over.OverMorphism.ext hb_left
  have hwfst : w.fst = (⟨⟨π⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op C0⟩) := by
    have h1 : pt (yoneda.obj T) (T := C0) w.fst = π := by
      have h2 : pt (yoneda.obj T) (T := C0) (ULiftHom.objDown.{1, 1} xP.fst) = π := hb
      rw [hx1] at h2
      exact h2
    exact ULift.ext (Discrete.ext h1)
  have hFval : pt (yoneda.obj Y.scheme) (T := C0.left)
        (ULiftHom.objDown.{1, 1}
          (((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj xP.snd)) =
      ξ0.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom := by
    have h := (hA T C0 ξ0 xP).2.2
    change _ = valx.left ≫ ξ0.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom at h
    rw [harrow, CategoryTheory.Over.id_left, Category.id_comp] at h
    exact h
  let η0 : Mn1.obj ⟨op C0⟩ := w.snd
  have hTarget : pt (yoneda.obj Y.scheme) (T := C0.left)
        (ULiftHom.objDown.{1, 1}
          (((universalTargetMorphism Y n β).app ⟨op C0⟩).toFunctor.obj
            ((eFirst.app ⟨op C0⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} η0)))) =
      ξ0.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom := by
    rw [← hx2]
    exact hFval
  let ptId : ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1}).obj ⟨op T⟩ :=
    ULiftHom.objUp.{1, 1} (ULift.up (Discrete.mk (𝟙 T)))
  let atPointB :=
    (Cat.Hom.toNatIso ((cl T ξ0).naturality bT.op.toLoc)).app ptId ≪≫
      ((F.comp catULift.{1}).map bT.op.toLoc).toFunctor.mapIso (atId T ξ0)
  let iso1 : ((tautologicalCurve Y n β).2.app ⟨op C0⟩).toFunctor.obj
        ((eFirst.app ⟨op C0⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} η0)) ≅
      ULiftHom.objUp.{1, 1} ((d.1.app ⟨op C0⟩).toFunctor.obj η0) :=
    { hom := (θe.hom.as.app ⟨op C0⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} η0)
      inv := (θe.inv.as.app ⟨op C0⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} η0)
      hom_inv_id := congrArg (fun τ => τ.toNatTrans.app (ULiftHom.objUp.{1, 1} η0))
        (congrArg (fun m => m.as.app ⟨op C0⟩) θe.hom_inv_id)
      inv_hom_id := congrArg (fun τ => τ.toNatTrans.app (ULiftHom.objUp.{1, 1} η0))
        (congrArg (fun m => m.as.app ⟨op C0⟩) θe.inv_hom_id) }
  let iso2 := xP.iso.symm ≪≫ atPointB
  have hvalDiag : 𝟙 C0.left =
      yoneda.preimage (xP.snd.snd.val.section_.hom ≫ xP.snd.iso.inv.hom.iso.hom.1.left.hom) ≫
        iso2.hom.down.hom.iso.hom.hom.curve.hom ≫
        pullback.fst ξ0.obj.of.obj.curve.toBase bT.left := by
    have h := (hA T C0 ξ0 xP).2.1
    change valx.left = _ at h
    rw [harrow] at h
    exact h
  obtain ⟨ψ, hdiag⟩ := curveSquare_diag_transport Y n β T ξ0 η0 π bT hb
    ((d.1.app ⟨op C0⟩).toFunctor.obj η0)
    ((eFirst.app ⟨op C0⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} η0)) xP.snd hx2
    iso1 iso2 (d.2.2.2 C0 η0) (hSection C0 η0) hvalDiag
  let yM : (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor.obj ⟨op C0.left⟩ :=
    (inclFibre (F := Mn1) C0.left C0.hom).obj η0
  let Lleft : (schemeStack C0.left).toSchPseudofunctor ⟶
      (stableMapDMRealization Y (n + 1) β).X.toSchPseudofunctor :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.yonedaEquiv C0.left
      (stableMapDMRealization Y (n + 1) β).X).inverse.obj yM
  let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
  let hT : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
  let πS : StackOver.Hom hC hT := Over.homMk (schemeStackMap π.left) (by
      change (schemeStackMap π.left).vcomp (schemeStackMap T.hom) = schemeStackMap C0.hom
      rw [← schemeStackMap_comp_eq, Over.w π])
  let L : StackOver.Hom hC (stableMapDMRealization Y (n + 1) β) :=
    StackOver.Hom.mk' Lleft (curveSquare_L_str Y (n + 1) β C0 η0)
  obtain ⟨iB, hB⟩ := exists_isSliceInclusion (S := Spec (.of ℂ)) F
  obtain ⟨iC, hC_inc⟩ := exists_isSliceInclusion (S := Spec (.of ℂ)) Mn1
  let ip := curveSquare_ip hB T (show (schemeStack T.left).toSchPseudofunctor ⟶
      sliceExtension F from f.left) ξ0 hx0_mk cl0 (atId T ξ0)
  obtain ⟨iq⟩ := coherent_slice_iso_of_eq hG hS hG1 hS1
    (rfl : stableMapDMRealization Y (n + 1) β = StackOver.ofSlice Mn1 hG1 hS1)
    (rfl : stableMapDMRealization Y n β = StackOver.ofSlice F hG hS)
    (degreeForgetfulMorphism_realization Y (n + 1) β)
    (degreeForgetfulMorphism_realization Y n β) hC_inc hB d.1 g hCoh
  have hLval : (L.left.app ⟨op C0.left⟩).toFunctor.obj
      (⟨⟨𝟙 C0.left⟩⟩ : (schemeStack C0.left).toSchPseudofunctor.obj ⟨op C0.left⟩) ≅ yM :=
    (StackInGroupoids.yonedaEquiv C0.left
      (stableMapDMRealization Y (n + 1) β).X).counitIso.app yM
  obtain ⟨θ, hfib⟩ := curveSquare_exists_theta_equiv hG hS hG1 hS1
    (rfl : stableMapDMRealization Y n β = StackOver.ofSlice F hG hS)
    (rfl : stableMapDMRealization Y (n + 1) β = StackOver.ofSlice Mn1 hG1 hS1)
    T C0 π p0 d.1 hB hC_inc (curveSquare_iT T) (curveSquare_iT_obj T)
    f g ip iq w hw hwfst πS rfl L hLval
  exact ⟨ξ0, πS, L, η0, θ, rfl, rfl, hfib, ⟨hLval⟩, hTarget, ψ, hdiag⟩

/-- Pulling back the first-marking stabilization morphism along a morphism from a scheme gives
the 2-Cartesian square with apex the total curve of the classified stable map. -/
theorem stabilizationPullback_curveSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hβ : β ≠ 0) (T : Over (Spec (.of ℂ))) [LocallyOfFiniteType T.hom]
    (f : StackOver.Hom ⟨schemeStack T.left, schemeStackMap T.hom⟩
      (stableMapDMRealization Y n β)) :
    let g := (actualStabilizationStableRange Y n β (Or.inl hβ)).2.val.2.1
    let Yn1 := schemePower Y.over (n + 1)
    ∃ ξ : GenusZeroStableMap Y.over n β T,
      let C : Over (Spec (.of ℂ)) := Over.mk (ξ.toStableMap.obj.of.obj.curve.toBase ≫ T.hom)
      let π : C ⟶ T := Over.homMk ξ.toStableMap.obj.of.obj.curve.toBase rfl
      let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C.left, schemeStackMap C.hom⟩
      let hT : StackOver (Spec (.of ℂ)) := ⟨schemeStack T.left, schemeStackMap T.hom⟩
      let hYn1 : StackOver (Spec (.of ℂ)) := ⟨schemeStack Yn1.left, schemeStackMap Yn1.hom⟩
      ∃ (φ : C ⟶ Yn1) (πS : StackOver.Hom hC hT)
        (L : StackOver.Hom hC (stableMapDMRealization Y (n + 1) β))
        (φS : StackOver.Hom hC hYn1)
        (θ : @Iso _
          (Pseudofunctor.StrongTrans.homCategory (F := hC.X.toSchPseudofunctor)
            (G := (stableMapDMRealization Y n β).X.toSchPseudofunctor))
          (Pseudofunctor.StrongTrans.vcomp πS.left f.left)
          (Pseudofunctor.StrongTrans.vcomp L.left g.left)),
        πS.left = schemeStackMap π.left ∧ φS.left = schemeStackMap φ.left ∧
        φ.left ≫ WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0 =
          ξ.toStableMap.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom ∧
        L.left.vcomp (evaluationProductMorphism Y (n + 1) β).left = φS.left ∧
        (StackOver.twoFibreProductLiftWithCells f g πS L θ).1.left.IsFiberwiseEquiv := by
  letI := degreeStableMapProperty_isClosed Y n β
  letI := degreeStableMapProperty_isClosed Y (n + 1) β
  intro g Yn1
  obtain ⟨ξ0, πS, L, η0, θ, hπS, hLleft, hfib, -, hTarget, -⟩ :=
    stabilizationPullback_curveSquare_stableRange Y n β (Or.inl hβ) T f
  let toStable : (stableMapSlicePseudofunctor Y.over.hom n).obj ⟨op T⟩ :=
    ⟨ξ0.obj, degreeStableMapProperty_stable ξ0.property⟩
  letI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  have hfiber : markedMapDegreeLocus Y.over.left Y.over.hom n T inferInstance toStable.obj β = Set.univ := by
    change markedMapDegreeLocus Y.scheme Y.structureMap n T inferInstance toStable.obj β = Set.univ
    apply markedMapDegreeLocus_eq_univ_of_prop
    exact degreeStableMapProperty_degree ξ0.property
  let ξ : GenusZeroStableMap Y.over n β T := ⟨toStable, hfiber⟩
  let C0 : Over (Spec (.of ℂ)) := Over.mk (ξ0.obj.of.obj.curve.toBase ≫ T.hom)
  let hC : StackOver (Spec (.of ℂ)) := ⟨schemeStack C0.left, schemeStackMap C0.hom⟩
  let φ : C0 ⟶ schemePower Y.over (n + 1) :=
    schemePowerLift Y.over (n + 1) (fun i => degreeEvaluationOver Y (n + 1) β C0 i η0)
  let hYn1 : StackOver (Spec (.of ℂ)) :=
    ⟨schemeStack (schemePower Y.over (n + 1)).left,
      schemeStackMap (schemePower Y.over (n + 1)).hom⟩
  let φS : StackOver.Hom hC hYn1 := Over.homMk (schemeStackMap φ.left) (by
      change (schemeStackMap φ.left).vcomp
          (schemeStackMap (schemePower Y.over (n + 1)).hom) = schemeStackMap C0.hom
      rw [← schemeStackMap_comp_eq, Over.w φ])
  have hEvalEq : L.left.vcomp (evaluationProductMorphism Y (n + 1) β).left = φS.left := by
    rw [hLleft]
    exact curveSquare_eval_eq Y (n + 1) β C0 η0
  let act : ActualStabilizationData Y n β hβ :=
    (actualStabilizationStableRange Y n β (Or.inl hβ)).2
  obtain ⟨_, _, _, ⟨hev0⟩⟩ := firstMarkStabilizationCurveComparison Y n β hβ act
  have hCoord0 : φ.left ≫ WidePullback.π (fun _ : Fin (n + 1) => Y.over.hom) 0 =
      ξ.toStableMap.obj.of.obj.map ≫ pullback.fst Y.structureMap T.hom :=
    (curveSquare_coord0 Y n β hβ C0 η0 _ (Iso.refl _) hev0).trans hTarget
  exact ⟨ξ, φ, πS, L, φS, θ, hπS, rfl, hCoord0, hEvalEq, hfib⟩

end HodgeAtoms.Stack
