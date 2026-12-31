module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.representative
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover

import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_point_equiv
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.slice_points.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.comparison_data.target_map_from_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.eFirst_eval_zero.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization_stable_range.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.degreeEvaluationOver.api
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public section
open Bicategory Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "fg(" F "," n "," β "," s ")" =>
  (actualStabilizationStableRange F n β s).2.val.2.1


/-- Maps to a scheme agree if their values on every object agree as scheme points. -/
theorem qrrIndexTargetExt {X : StackInGroupoids.{0}} {S : Scheme.{0}}
    (f f' : StackInGroupoids.Hom X (schemeStack S))
    (e : ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      ((f.app ⟨op T⟩).toFunctor.obj x).down.as =
        ((f'.app ⟨op T⟩).toFunctor.obj x).down.as) : f = f' := by
  have sub : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
      (a b : (schemeStack S).toSchPseudofunctor.obj V) (u v : a ⟶ b), u = v :=
    fun V a b u v => Discrete.hom_eq (X := a.down) (Y := b.down)
  cases f with
  | mk app nat nn nid ncomp =>
  cases f' with
  | mk app' nat' nn' nid' ncomp' =>
  have happ : app = app' := by
    funext T
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y u => sub _ _ _ _ _)
    exact ULift.ext (Discrete.ext (e T.as.unop x))
  subst happ
  have hnat : @nat = @nat' := by
    funext a b g
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext x
    exact sub _ _ _ _ _
  subst hnat
  rfl

/-- Test equality of maps to a scheme on families over the slice. -/
theorem qrrIndexSliceExt {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (u v : StackInGroupoids.Hom M(F,n+1,β).X (schemeStack F.scheme))
    (h : letI := degreeStableMapProperty_isClosed F (n+1) β
      ∀ (W : Scheme.{0}) (g : W ⟶ Spec (.of ℂ))
      (x : (degreeStableMapProperty F (n+1) β).fullsubcategory.obj ⟨op (Over.mk g)⟩),
      ((u.app ⟨op W⟩).toFunctor.obj ((inclFibre W g).obj x)).down.as =
      ((v.app ⟨op W⟩).toFunctor.obj ((inclFibre W g).obj x)).down.as) : u = v := by
  let := degreeStableMapProperty_isClosed F (n+1) β
  apply qrrIndexTargetExt (X := M(F,n+1,β).X) (S := F.scheme)
  intro W z
  let D := (degreeStableMapProperty F (n+1) β).fullsubcategory
  let y : (totalProj D).Fiber W := z
  let g := SliceExtension.g y
  let x : D.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
  have hy : z = (inclFibre (F := D) W g).obj x := (SliceExtension.mk_eta y).symm
  rw [hy]
  exact h W g x

/-- The section of the contracted family evaluates to the first factor of joint evaluation. -/
theorem qrrIndexEval {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (W : Scheme.{0}) (g : W ⟶ Spec (.of ℂ)) :
    letI := degreeStableMapProperty_isClosed F (n+1) β
    ∀ x : (degreeStableMapProperty F (n+1) β).fullsubcategory.obj ⟨op (Over.mk g)⟩,
    let b := (((actualStabilizationStableRange F n β stable).2.val.2.2.1).app
      ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x)
    yoneda.preimage (b.snd.val.section_.hom ≫ b.iso.inv.hom.iso.hom.1.left.hom) ≫
      b.fst.obj.of.obj.map ≫ pullback.fst F.structureMap g =
      ((((evaluationProductMorphism F (n+1) β).left.vcomp
        (schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0))).app
          ⟨op W⟩).toFunctor.obj ((inclFibre W g).obj x)).down.as := by
  let := degreeStableMapProperty_isClosed F n β
  let := degreeStableMapProperty_isClosed F (n+1) β
  intro x b
  obtain ⟨e0⟩ := actualStabilizationStableRange_eFirst_eval_zero F n β stable
  have h₃ := Pseudofunctor.ofPresheaf.eq_of_hom (X := op W) (P := yoneda.obj F.scheme)
    ((e0.hom.as.app ⟨op (Over.mk g)⟩).toNatTrans.app (ULiftHom.objUp.{1,1} x)).down
  let ev := fun i => degreeEvaluationOver F (n+1) β (Over.mk g) i x
  have h₄ := degreeEvaluationOver_left_eq_eval F (n+1) β (Over.mk g) 0 x
  have h₅ := congrArg (fun a : Over.mk g ⟶ F.over => a.left) (schemePowerLift_proj F.over (n+1) ev 0)
  have h₆ := evaluationProductMorphism_onFamily F (n+1) β W g x
  let π := WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0
  have h₇ := schemeStackMap_app_obj_point π (b := op W)
    ((((evaluationProductMorphism F (n+1) β).left.app ⟨op W⟩).toFunctor.obj
      ((inclFibre W g).obj x)).down.as)
  exact h₃.trans (h₄.symm.trans (h₅.symm.trans
    ((congrArg (fun a => a ≫ π) h₆.symm).trans (congrArg (fun w => w.down.as) h₇.symm))))

/-- The values on the included slice determine the comparison with evaluation. -/
theorem qrrIndexSliceTarget {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (U : StableMapUniversalCurve F n β)
    (k : StackInGroupoids.Hom M(F,n+1,β).X U.curve)
    (E : sliceExtension (tautologicalCurve F n β).1 ⟶ U.curve.toSchPseudofunctor.comp catULift.{1})
    (pt : ∀ (W : Scheme.{0}) (g : W ⟶ Spec (.of ℂ))
      (x : (tautologicalCurve F n β).1.obj ⟨op (Over.mk g)⟩),
      ((U.f.app ⟨op W⟩).toFunctor.obj ((E.app ⟨op W⟩).toFunctor.obj
        ((inclFibre W g).obj x))).down.as =
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        x.fst.obj.of.obj.map ≫ pullback.fst F.structureMap g)
    (law : letI := degreeStableMapProperty_isClosed F (n+1) β
      ∀ (W : Scheme.{0}) (g : W ⟶ Spec (.of ℂ))
        (x : (degreeStableMapProperty F (n+1) β).fullsubcategory.obj ⟨op (Over.mk g)⟩),
        Nonempty (@Iso ((U.curve.toSchPseudofunctor.comp catULift.{1}).obj ⟨op W⟩) _
          (ULiftHom.objUp.{1,1} ((k.app ⟨op W⟩).toFunctor.obj ((inclFibre W g).obj x)))
          ((E.app ⟨op W⟩).toFunctor.obj ((inclFibre W g).obj
            ((((actualStabilizationStableRange F n β stable).2.val.2.2.1).app
              ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x)))))) :
    k.vcomp U.f = (evaluationProductMorphism F (n+1) β).left.vcomp
      (schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)) := by
  let := degreeStableMapProperty_isClosed F (n+1) β
  apply qrrIndexSliceExt (F := F) (n := n) (β := β)
  intro W g x
  let t := (actualStabilizationStableRange F n β stable).2.val.2.2.1
  let b := (t.app ⟨op (Over.mk g)⟩).toFunctor.obj (ULiftHom.objUp.{1,1} x)
  obtain ⟨j⟩ := law W g x
  let down : ULiftHom.{1} (U.curve.toSchPseudofunctor.obj ⟨op W⟩) ⥤
      U.curve.toSchPseudofunctor.obj ⟨op W⟩ := ULiftHom.down
  have h₁ := schemeStack_point_eq_of_iso U.f (T := W) (down.mapIso j)
  have h₂ := pt W g b
  exact h₁.trans (h₂.trans (qrrIndexEval stable W g x))

/-- Naturality of the comparison of lifted inclusions is unaffected by reassociation. -/
theorem qrrIndexCoherence {S : Scheme.{0}}
    {G : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (iG : G ⟶ (Over.forget S).op.toPseudofunctor.comp (sliceExtension G))
    (jG : G.comp catULift.{1} ⟶
      (Over.forget S).op.toPseudofunctor.comp ((sliceExtension G).comp catULift.{1}))
    (eG : ∀ T, jG.app T ≅ (liftStrongTrans.{1} iG).app T)
    (hjG : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (G.comp catULift.{1}).map f ◁ (eG b).hom ≫ ((liftStrongTrans.{1} iG).naturality f).hom =
        (jG.naturality f).hom ≫ (eG a).hom ▷
          ((Over.forget S).op.toPseudofunctor.comp ((sliceExtension G).comp catULift.{1})).map f) :
    ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      (G.comp catULift.{1}).map f ◁ (eG b).hom ≫ ((liftStrongTrans.{1} iG).naturality f).hom =
        (jG.naturality f).hom ≫ (eG a).hom ▷
          (((Over.forget S).op.toPseudofunctor.comp (sliceExtension G)).comp catULift.{1}).map f :=
  fun f => hjG f

attribute [local irreducible] IsCoherentSliceComparison sliceExtension in
set_option cleanup.letToHave false in
/-- The extra marking presents the given universal map, compatibly with evaluation. -/
theorem qrrFlowGRRScheme_indexCurve {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)}
    (stable : β ≠ 0 ∨ 3 ≤ n) (U : StableMapUniversalCurve F n β) :
    ∃ k : StackInGroupoids.Hom M(F,n+1,β).X U.curve, k.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(F,n+1,β).X.toSchPseudofunctor) (G := M(F,n,β).X.toSchPseudofunctor))
        (k.vcomp U.proj) fg(F,n,β,stable).left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M(F,n+1,β).X.toSchPseudofunctor) (G := (schemeStack F.scheme).toSchPseudofunctor))
        (k.vcomp U.f) ((evaluationProductMorphism F (n+1) β).left.vcomp
          (schemeStackMap (WidePullback.π (fun _ : Fin (n+1) => F.over.hom) 0)))) := by
  let := degreeStableMapProperty_isClosed F n β
  let := degreeStableMapProperty_isClosed F (n + 1) β
  obtain ⟨θ, hc⟩ := actualStabilizationStableRange_theta_and_coherent F n β stable _ _ _ rfl rfl rfl
  obtain ⟨iU, iM, jM, E, π0, hiU, hiM, P, eM, hjM, he, heq, pt⟩ :=
    qrrFlowGRRTargetOnSlice U
  have hπ : π0 = U.proj := eq_of_heq heq
  have key := @qrrPresentedEquiv (Spec (.of ℂ))
    (degreeStableMapProperty F (n + 1) β).fullsubcategory (degreeStableMapProperty F n β).fullsubcategory
    (tautologicalCurve F n β).1 U.curve.toSchPseudofunctor (fun T => U.curve.isGroupoid T.unop)
    iM hiM iU hiU jM eM (@qrrIndexCoherence _ _ iM jM eM hjM) E he π0 (tautologicalCurve F n β).2 P
    fg(F,n,β,stable).left
    (actualStabilizationStableRange F n β stable).2.val.1 hc
    (actualStabilizationStableRange F n β stable).2.val.2.2.1 θ
    (fun T => actualStabilizationStableRange_eFirst_isEquivalence F n β stable T.as.unop)
  obtain ⟨k, hk, ⟨l⟩, law⟩ := key
  rw [hπ] at l
  refine ⟨k, (StackInGroupoids.Hom.isFiberwiseEquiv_iff (X := M(F,n+1,β).X) (Y := U.curve) k).mpr hk, ⟨l⟩, ⟨eqToIso ?_⟩⟩
  refine qrrIndexSliceTarget stable U k E ?_ law
  intro W g x
  have h := pt W g x
  rw [hiU.choose (Over.mk g)] at h
  exact h

end HodgeAtoms
