module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import StacksFrontier.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionId
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionComp

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones CategoricalPullback
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory


namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

local notation "coordOf" w:arg =>
  normalActionScalarCoordinate (N := S.Z.X) (X := schemeStack X) S.Z.toBase
    (schemeStackMap (𝟙 X)) ⟨_, w⟩

/-! ### The action strong transformation `actionDomain ⟶ S.Z.X` -/

private def actionApp (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V ⥤
      S.Z.X.toSchPseudofunctor.obj V where
  obj w := S.scaleFiberObj (coordOf w) w.snd
  map {w₁ w₂} φ :=
    S.scaleFiberMap (coordOf w₁) φ.snd ≫
      eqToHom (congrArg (fun c => S.scaleFiberObj c w₂.snd) (S.coordOf_eq φ))
  map_id w := by
    rw [eqToHom_refl, Category.comp_id]
    exact S.scaleFiberMap_id (coordOf w) w.snd
  map_comp {w₁ w₂ w₃} φ ψ := by
    have h1 : coordOf w₁ = coordOf w₂ := S.coordOf_eq φ
    have h2 : coordOf w₂ = coordOf w₃ := S.coordOf_eq ψ
    have haux : ∀ {r₁ r₂ r₃ : Γ(V.as.unop, ⊤)} (hr1 : r₁ = r₂) (hr2 : r₂ = r₃)
        (p1 : S.scaleFiberObj r₁ w₃.snd = S.scaleFiberObj r₃ w₃.snd)
        (p2 : S.scaleFiberObj r₁ w₂.snd = S.scaleFiberObj r₂ w₂.snd)
        (p3 : S.scaleFiberObj r₂ w₃.snd = S.scaleFiberObj r₃ w₃.snd),
        S.scaleFiberMap r₁ (φ.snd ≫ ψ.snd) ≫ eqToHom p1 =
          (S.scaleFiberMap r₁ φ.snd ≫ eqToHom p2) ≫ (S.scaleFiberMap r₂ ψ.snd ≫ eqToHom p3) := by
      rintro r₁ _ _ rfl rfl p1 p2 p3
      simp only [eqToHom_refl, Category.comp_id]
      exact S.scaleFiberMap_comp r₁ φ.snd ψ.snd
    exact haux h1 h2 _ _ _


private lemma actionNatObj_hobjL {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor ⋙
        S.actionApp V').obj w =
      (S.fibFunctor (Over.mk (f.as.unop ≫ S.fiberBase w.snd))).obj
        ((S.scaleQ (Over.mk (f.as.unop ≫ S.fiberBase w.snd))
            (f.as.unop.appTop (coordOf w))).obj
          ((S.Q.map (Over.homMk f.as.unop rfl :
              Over.mk (f.as.unop ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd)).op.toLoc).toFunctor.obj
            (S.fiberObj w.snd))) := by
  change S.scaleFiberObj
      (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor.obj w))
      (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor.obj w).snd = _
  rw [S.coordOf_pull f w, S.actionDomain_map_obj_snd f w]
  conv_lhs => rw [← S.fiber_mk_eta w.snd]
  rcases V with ⟨⟨T⟩⟩; rcases V' with ⟨⟨T'⟩⟩
  obtain ⟨f₁, rfl⟩ : ∃ f₁ : T' ⟶ T, f = f₁.op.toLoc := ⟨f.as.unop, rfl⟩
  rw [S.pull_obj_fibFunctor, S.scaleFiberObj_mk]
  rfl

private lemma actionNatObj_hobjR {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (S.fibFunctor (Over.mk (f.as.unop ≫ S.fiberBase w.snd))).obj
        ((S.Q.map (Over.homMk f.as.unop rfl :
            Over.mk (f.as.unop ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w.snd)) (coordOf w)).obj (S.fiberObj w.snd))) =
      (S.actionApp V ⋙ (S.Z.X.toSchPseudofunctor.map f).toFunctor).obj w := by
  rcases V with ⟨⟨T⟩⟩; rcases V' with ⟨⟨T'⟩⟩
  obtain ⟨f₁, rfl⟩ : ∃ f₁ : T' ⟶ T, f = f₁.op.toLoc := ⟨f.as.unop, rfl⟩
  exact (S.pull_obj_fibFunctor f₁ (S.fiberBase w.snd)
    ((S.scaleQ (Over.mk (S.fiberBase w.snd)) (coordOf w)).obj (S.fiberObj w.snd))).symm.trans
      (congrArg (S.Z.X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj
        ((S.scaleFiberObj_mk (S.fiberBase w.snd) (coordOf w) (S.fiberObj w.snd)).symm.trans
          (congrArg (S.scaleFiberObj (coordOf w)) (S.fiber_mk_eta w.snd))))

private def actionNatObj {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor ⋙
        S.actionApp V').obj w ≅
      (S.actionApp V ⋙ (S.Z.X.toSchPseudofunctor.map f).toFunctor).obj w :=
  eqToIso (S.actionNatObj_hobjL f w) ≪≫
    (S.fibFunctor (Over.mk (f.as.unop ≫ S.fiberBase w.snd))).mapIso
      ((S.scaleQRestrictIso (Over.homMk f.as.unop rfl :
          Over.mk (f.as.unop ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd))
        (coordOf w)).app (S.fiberObj w.snd)) ≪≫
    eqToIso (S.actionNatObj_hobjR f w)

private lemma actionApp_map (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V}
    (φ : w₁ ⟶ w₂) :
    (S.actionApp V).map φ =
      S.scaleFiberMap (coordOf w₁) φ.snd ≫
        eqToHom (congrArg (fun c => S.scaleFiberObj c w₂.snd) (S.coordOf_eq φ)) := rfl

private lemma actionNatObj_hom {T T' : Scheme.{0}} (f : T' ⟶ T)
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩)
    (pL : S.scaleFiberObj
        (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f.op.toLoc).toFunctor.obj w))
        (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f.op.toLoc).toFunctor.obj w).snd =
      (S.fibFunctor (Over.mk (f ≫ S.fiberBase w.snd))).obj
        ((S.scaleQ (Over.mk (f ≫ S.fiberBase w.snd)) (f.appTop (coordOf w))).obj
          ((S.Q.map (Over.homMk f rfl :
            Over.mk (f ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd)).op.toLoc).toFunctor.obj
            (S.fiberObj w.snd))))
    (pR : (S.fibFunctor (Over.mk (f ≫ S.fiberBase w.snd))).obj
        ((S.Q.map (Over.homMk f rfl :
          Over.mk (f ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w.snd)) (coordOf w)).obj (S.fiberObj w.snd))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (S.scaleFiberObj (coordOf w) w.snd)) :
    (S.actionNatObj f.op.toLoc w).hom =
      eqToHom pL ≫
      (S.fibFunctor (Over.mk (f ≫ S.fiberBase w.snd))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl :
          Over.mk (f ≫ S.fiberBase w.snd) ⟶ Over.mk (S.fiberBase w.snd)) (coordOf w)).hom.app
          (S.fiberObj w.snd)) ≫
      eqToHom pR := rfl


private lemma actionApp_obj (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (S.actionApp V).obj w = S.scaleFiberObj (coordOf w) w.snd := rfl

private lemma actionApp_obj_T {T : Scheme.{0}} (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩) :
    (S.actionApp ⟨op T⟩).obj w = S.scaleFiberObj (T := T) (coordOf w) w.snd := rfl

private lemma actionApp_map_T {T : Scheme.{0}} {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩} (φ : w₁ ⟶ w₂) :
    (S.actionApp ⟨op T⟩).map φ =
      S.scaleFiberMap (T := T) (coordOf w₁) φ.snd ≫
        eqToHom (congrArg (fun c => S.scaleFiberObj (T := T) c w₂.snd) (S.coordOf_eq φ)) := rfl

/-- Naturality of the action, stated over arbitrary arrows `ψ` of the pulled-back action domain
so that no concrete pullback is unfolded. -/
private lemma natural_generic {T T' : Scheme.{0}} (f₀ : T' ⟶ T)
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩} (φ : w₁ ⟶ w₂)
    {w₁' w₂' : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T'⟩} (ψ : w₁' ⟶ w₂')
    (hw₁ : w₁'.snd = (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w₁.snd)
    (hw₂ : w₂'.snd = (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w₂.snd)
    (hψ : HEq ψ.snd ((S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.map φ.snd))
    (hc₁ : coordOf w₁' = f₀.appTop (coordOf w₁))
    (hc₂ : coordOf w₂' = f₀.appTop (coordOf w₂))
    (pL₂ : S.scaleFiberObj (coordOf w₂') w₂'.snd =
      (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₂.snd))).obj
        ((S.scaleQ (Over.mk (f₀ ≫ S.fiberBase w₂.snd)) (f₀.appTop (coordOf w₂))).obj
          ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₂.snd) ⟶ Over.mk (S.fiberBase w₂.snd)).op.toLoc).toFunctor.obj (S.fiberObj w₂.snd))))
    (pR₂ : (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₂.snd))).obj
        ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₂.snd) ⟶ Over.mk (S.fiberBase w₂.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w₂.snd)) (coordOf w₂)).obj (S.fiberObj w₂.snd))) =
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj (S.scaleFiberObj (coordOf w₂) w₂.snd))
    (pL₁ : S.scaleFiberObj (coordOf w₁') w₁'.snd =
      (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₁.snd))).obj
        ((S.scaleQ (Over.mk (f₀ ≫ S.fiberBase w₁.snd)) (f₀.appTop (coordOf w₁))).obj
          ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₁.snd) ⟶ Over.mk (S.fiberBase w₁.snd)).op.toLoc).toFunctor.obj (S.fiberObj w₁.snd))))
    (pR₁ : (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₁.snd))).obj
        ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₁.snd) ⟶ Over.mk (S.fiberBase w₁.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w₁.snd)) (coordOf w₁)).obj (S.fiberObj w₁.snd))) =
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj (S.scaleFiberObj (coordOf w₁) w₁.snd)) :
    (S.actionApp ⟨op T'⟩).map ψ ≫
      (eqToHom pL₂ ≫ (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₂.snd))).map
        ((S.scaleQRestrictIso (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₂.snd) ⟶ Over.mk (S.fiberBase w₂.snd)) (coordOf w₂)).hom.app (S.fiberObj w₂.snd)) ≫ eqToHom pR₂) =
    (eqToHom pL₁ ≫ (S.fibFunctor (Over.mk (f₀ ≫ S.fiberBase w₁.snd))).map
        ((S.scaleQRestrictIso (Over.homMk f₀ rfl : Over.mk (f₀ ≫ S.fiberBase w₁.snd) ⟶ Over.mk (S.fiberBase w₁.snd)) (coordOf w₁)).hom.app (S.fiberObj w₁.snd)) ≫ eqToHom pR₁) ≫
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.map ((S.actionApp ⟨op T⟩).map φ) := by
  have hh := S.actionNat_natural_components f₀ (a₁ := w₁.snd) (a₂ := w₂.snd) (a₁' := w₁'.snd)
    (a₂' := w₂'.snd) (r₁ := coordOf w₁) (r₂ := coordOf w₂) (r₁' := coordOf w₁') (r₂' := coordOf w₂')
    φ.snd hw₁ hw₂ ψ.snd hψ (S.coordOf_eq φ) hc₁ hc₂
  have hCore := hh (congrArg (fun c => S.scaleFiberObj (T := T') c w₂'.snd) (S.coordOf_eq ψ))
    pL₂ pR₂ pL₁ pR₁ (congrArg (fun c => S.scaleFiberObj (T := T) c w₂.snd) (S.coordOf_eq φ))
  rw [S.actionApp_map_T, S.actionApp_map_T]
  dsimp only [actionApp_obj_T]
  with_reducible_and_instances exact hCore

private lemma actionNat_natural {T T' : Scheme.{0}} (f₀ : T' ⟶ T)
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩}
    (φ : w₁ ⟶ w₂) :
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor ⋙
        S.actionApp ⟨op T'⟩).map φ ≫
      (S.actionNatObj f₀.op.toLoc w₂).hom =
    (S.actionNatObj f₀.op.toLoc w₁).hom ≫
      (S.actionApp ⟨op T⟩ ⋙ (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor).map φ := by
  rw [Functor.comp_map, Functor.comp_map,
    S.actionNatObj_hom f₀ w₂ (S.actionNatObj_hobjL f₀.op.toLoc w₂) (S.actionNatObj_hobjR f₀.op.toLoc w₂),
    S.actionNatObj_hom f₀ w₁ (S.actionNatObj_hobjL f₀.op.toLoc w₁) (S.actionNatObj_hobjR f₀.op.toLoc w₁)]
  exact S.natural_generic f₀ φ (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.map φ)
    (S.actionDomain_map_obj_snd f₀.op.toLoc w₁) (S.actionDomain_map_obj_snd f₀.op.toLoc w₂)
    (by as_aux_lemma => exact heq_of_eq (twoFibreProductMap_map_snd _ _ f₀.op.toLoc φ))
    (S.coordOf_pull f₀.op.toLoc w₁) (S.coordOf_pull f₀.op.toLoc w₂) _ _ _ _

private lemma actionNat_natural_loc {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V}
    (φ : w₁ ⟶ w₂) :
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor ⋙
        S.actionApp V').map φ ≫
      (S.actionNatObj f w₂).hom =
    (S.actionNatObj f w₁).hom ≫
      (S.actionApp V ⋙ (S.Z.X.toSchPseudofunctor.map f).toFunctor).map φ := by
  rcases V with ⟨⟨T⟩⟩; rcases V' with ⟨⟨T'⟩⟩
  obtain ⟨f₀, hf⟩ : ∃ f₀ : T' ⟶ T, f = f₀.op.toLoc := ⟨f.as.unop, rfl⟩
  subst hf
  exact S.actionNat_natural f₀ φ

private def actionNat {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V') :
    ((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor ⋙
        S.actionApp V' ≅
      S.actionApp V ⋙ (S.Z.X.toSchPseudofunctor.map f).toFunctor :=
  NatIso.ofComponents (S.actionNatObj f) (fun φ => S.actionNat_natural_loc f φ)


private lemma actionNat_id_app (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (S.actionNat (𝟙 V)).hom.app w ≫
        (S.Z.X.toSchPseudofunctor.mapId V).hom.toNatTrans.app ((S.actionApp V).obj w) =
      (S.actionApp V).map
        (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapId V).hom.toNatTrans.app w) := by
  rcases V with ⟨⟨T⟩⟩
  let idT : T ⟶ T := 𝟙 T
  have hidT : idT = 𝟙 T := rfl
  let w' := ((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map (𝟙 ⟨op T⟩)).toFunctor.obj w
  have ha' := S.actionDomain_map_obj_snd (𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)) w
  have hu_id : HEq (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapId ⟨op T⟩).hom.toNatTrans.app w).snd
      ((S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app w.snd) :=
    by as_aux_lemma => exact heq_of_eq (twoFibreProductMapId_app _ _ (op T) w).2.1
  have hsc : coordOf w' = idT.appTop (coordOf w) :=
    S.coordOf_pull (𝟙 ⟨op T⟩) w
  have hp2 : S.scaleFiberObj (coordOf w') w.snd =
      S.scaleFiberObj (coordOf w) w.snd :=
    congrArg (fun c => S.scaleFiberObj c w.snd)
      (S.coordOf_eq
        (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapId ⟨op T⟩).hom.toNatTrans.app w))
  have hCore := S.actionNat_id_app_aux idT hidT (S.fiberBase w.snd) (S.fiberObj w.snd) (S.fiber_mk_eta w.snd)
    ha' (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapId ⟨op T⟩).hom.toNatTrans.app w).snd
    hu_id (coordOf w) (coordOf w') hsc
    (S.actionNatObj_hobjL (𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)) w) (S.actionNatObj_hobjR (𝟙 (⟨op T⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ)) w) hp2
  dsimp only [actionNat, NatIso.ofComponents, actionNatObj, Iso.trans_hom,
    eqToIso.hom, Functor.mapIso_hom, Functor.comp_obj, actionApp, Iso.app]
  dsimp only [eqToIso, LocallyDiscrete.comp_as, LocallyDiscrete.id_as, Quiver.Hom.toLoc,
    CategoryTheory.unop_comp, CategoryTheory.unop_id, Quiver.Hom.unop_op, Over.mk_left,
    Over.mk_hom] at hCore ⊢
  with_reducible_and_instances exact hCore


private lemma actionNat_comp_app {V₀ V₁ V₂ : LocallyDiscrete Scheme.{0}ᵒᵖ}
    (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂)
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V₀) :
    (S.actionNat (f ≫ g)).hom.app w ≫
        (S.Z.X.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((S.actionApp V₀).obj w) =
      (S.actionApp V₂).map
          (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapComp f g).hom.toNatTrans.app w) ≫
        (S.actionNat g).hom.app
          (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor.obj w) ≫
        (S.Z.X.toSchPseudofunctor.map g).toFunctor.map ((S.actionNat f).hom.app w) := by
  rcases V₀ with ⟨⟨T₀⟩⟩; rcases V₁ with ⟨⟨T₁⟩⟩; rcases V₂ with ⟨⟨T₂⟩⟩
  obtain ⟨f₀, hf⟩ : ∃ f₀ : T₁ ⟶ T₀, f = f₀.op.toLoc := ⟨f.as.unop, rfl⟩
  obtain ⟨g₁, hg⟩ : ∃ g₁ : T₂ ⟶ T₁, g = g₁.op.toLoc := ⟨g.as.unop, rfl⟩
  subst hf; subst hg
  let w1 := ((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w
  let w12 := ((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map (f₀.op.toLoc ≫ g₁.op.toLoc)).toFunctor.obj w
  let w2 := ((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map g₁.op.toLoc).toFunctor.obj w1
  have ha1' : w1.snd = (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w.snd :=
    S.actionDomain_map_obj_snd f₀.op.toLoc w
  have ha12' : w12.snd = (S.Z.X.toSchPseudofunctor.map (f₀.op.toLoc ≫ g₁.op.toLoc)).toFunctor.obj w.snd :=
    S.actionDomain_map_obj_snd (f₀.op.toLoc ≫ g₁.op.toLoc) w
  have ha2' : w2.snd = (S.Z.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj w1.snd :=
    S.actionDomain_map_obj_snd g₁.op.toLoc w1
  have hu_comp : HEq (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapComp f₀.op.toLoc g₁.op.toLoc).hom.toNatTrans.app w).snd
      ((S.Z.X.toSchPseudofunctor.mapComp f₀.op.toLoc g₁.op.toLoc).hom.toNatTrans.app w.snd) :=
    by as_aux_lemma => exact heq_of_eq (twoFibreProductMapComp_app _ _ f₀.op g₁.op w).2.1
  let fg : T₂ ⟶ T₀ := g₁ ≫ f₀
  have hfg : fg = g₁ ≫ f₀ := rfl
  have hsc1 : coordOf w1 = f₀.appTop (coordOf w) :=
    S.coordOf_pull f₀.op.toLoc w
  have hsc2 : coordOf w2 = g₁.appTop (coordOf w1) :=
    S.coordOf_pull g₁.op.toLoc w1
  have hsc12 : coordOf w12 = fg.appTop (coordOf w) :=
    S.coordOf_pull (f₀.op.toLoc ≫ g₁.op.toLoc) w
  have hp2 : S.scaleFiberObj (coordOf w12) w2.snd =
      S.scaleFiberObj (coordOf w2) w2.snd :=
    congrArg (fun c => S.scaleFiberObj c w2.snd)
      (S.coordOf_eq
        (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapComp f₀.op.toLoc g₁.op.toLoc).hom.toNatTrans.app w))
  have hCore := S.actionNat_comp_app_aux f₀ g₁ fg hfg (S.fiberBase w.snd) (S.fiberObj w.snd)
    (S.fiber_mk_eta w.snd) ha1' ha12' ha2'
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).mapComp f₀.op.toLoc g₁.op.toLoc).hom.toNatTrans.app w).snd hu_comp
    (by rw [ha1']; exact S.fiberBase_pull f₀ w.snd) (S.fiberObj w1.snd)
    (by
      have h := S.fiberObj_pull_heq f₀ w.snd
      exact (by rw [ha1'] : HEq (S.fiberObj w1.snd)
        (S.fiberObj ((S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w.snd))).trans h)
    (coordOf w) (coordOf w1) (coordOf w2) (coordOf w12)
    hsc1 hsc2 hsc12
    (S.actionNatObj_hobjL (f₀.op.toLoc ≫ g₁.op.toLoc) w)
    (S.actionNatObj_hobjR (f₀.op.toLoc ≫ g₁.op.toLoc) w)
    hp2
    (S.actionNatObj_hobjL g₁.op.toLoc w1)
    (S.actionNatObj_hobjR g₁.op.toLoc w1)
    (S.actionNatObj_hobjL f₀.op.toLoc w)
    (S.actionNatObj_hobjR f₀.op.toLoc w)
  dsimp only [actionNat, NatIso.ofComponents, actionNatObj, Iso.trans_hom,
    eqToIso.hom, Functor.mapIso_hom, Functor.comp_obj, actionApp, Iso.app]
  dsimp only [w1, w12, w2, fg, eqToIso, LocallyDiscrete.comp_as, LocallyDiscrete.id_as, Quiver.Hom.toLoc,
    CategoryTheory.unop_comp, CategoryTheory.unop_id, Quiver.Hom.unop_op, Over.mk_left,
    Over.mk_hom] at hCore ⊢
  with_reducible_and_instances exact hCore

/-- The scalar action strong transformation `actionDomain ⟶ S.Z.X`. -/
def actionTrans :
    actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X)) ⟶
      S.Z.X.toSchPseudofunctor :=
  Stacks.CategoryTheory.Pseudofunctor.catStrongTransOfIsLocallyDiscrete
    (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X)))
    S.Z.X.toSchPseudofunctor S.actionApp (fun h => S.actionNat h)
    S.actionNat_id_app
    (fun f g w => by with_reducible exact S.actionNat_comp_app f g w)

private lemma actionTrans_app_map (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V}
    (φ : w₁ ⟶ w₂) :
    (S.actionTrans.app V).toFunctor.map φ = (S.actionApp V).map φ := rfl

private lemma actionTrans_app_obj (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (S.actionTrans.app V).toFunctor.obj w = (S.actionApp V).obj w := rfl

/-- `actionTrans` commutes with projection to `schemeStack X`. -/
def actionTrans_over :
    S.actionTrans ≫ S.Z.toBase ≅
      TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} X ↘ X)) (schemeStackMap (𝟙 X)))
        S.Z.toBase ≫ S.Z.toBase :=
  schemeStackStrongTransIso (fun V w => by
    change schemeStackObj ((S.Z.toBase.app V).toFunctor.obj
      (S.scaleFiberObj (coordOf w) w.snd)) =
      schemeStackObj ((S.Z.toBase.app V).toFunctor.obj w.snd)
    have hs := S.toBase_fibFunctor_obj (S.fiberBase w.snd)
      ((S.scaleQ (Over.mk (S.fiberBase w.snd)) (coordOf w)).obj (S.fiberObj w.snd))
    have hw := S.toBase_fibFunctor_obj (S.fiberBase w.snd) (S.fiberObj w.snd)
    rw [S.fiber_mk_eta] at hw
    have hscale := S.scaleFiberObj_mk (S.fiberBase w.snd) (coordOf w) (S.fiberObj w.snd)
    rw [S.fiber_mk_eta] at hscale
    exact congrArg (fun z => schemeStackObj ((S.Z.toBase.app V).toFunctor.obj z)) hscale |>.trans
      (congrArg (fun z => schemeStackObj z) (hs.trans hw.symm)))

/-! ### The `PointedContractingA1Action` on `S.Z` -/

private lemma coordOf_scalarSection (T : Scheme.{0}) (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    coordOf ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).obj a) = r := by
  rw [normalActionScalarCoordinate_eq]
  exact AffineSpace.homOfVector_appTop_coord
    (schemeStackObj (((schemeStackMap (𝟙 X)).app ⟨op T⟩).toFunctor.obj
      ((S.Z.toBase.app ⟨op T⟩).toFunctor.obj a))) (fun _ : PUnit.{1} => r) PUnit.unit

def actionAtScalarIsoRaw (T : Scheme.{0}) (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj a ≅
      S.scaleFiberObj r a :=
  eqToIso (congrArg (fun c => S.scaleFiberObj c a)
    (S.coordOf_scalarSection T r a))

private lemma actionAtScalarIsoRaw_hom (T : Scheme.{0}) (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (S.actionAtScalarIsoRaw T r a).hom =
      eqToHom (congrArg (fun c => S.scaleFiberObj c a) (S.coordOf_scalarSection T r a)) := rfl

private lemma actionAtScalarIsoRaw_inv (T : Scheme.{0}) (r : Γ(T, ⊤))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (S.actionAtScalarIsoRaw T r a).inv =
      eqToHom (congrArg (fun c => S.scaleFiberObj c a) (S.coordOf_scalarSection T r a)).symm := rfl

def actionAtScalarIsoMk (T : Scheme.{0}) (r : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibFunctor (Over.mk g)).obj x) ≅
      (S.fibFunctor (Over.mk g)).obj ((S.scaleQ (Over.mk g) r).obj x) :=
  S.actionAtScalarIsoRaw T r ((S.fibFunctor (Over.mk g)).obj x) ≪≫
    eqToIso (S.scaleFiberObj_mk g r x)

lemma actionAtScalarIsoMk_eq (T : Scheme.{0}) (r : Γ(T, ⊤)) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    S.actionAtScalarIsoMk T r g x =
      S.actionAtScalarIsoRaw T r ((S.fibFunctor (Over.mk g)).obj x) ≪≫
        eqToIso (S.scaleFiberObj_mk g r x) := by
  unfold actionAtScalarIsoMk
  exact Eq.refl _

section scalarSteps
variable (T : Scheme.{0}) (r : Γ(T, ⊤)) {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b)

private lemma scalarMap_step1 : (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
    (S.actionTrans.app ⟨op T⟩).toFunctor).map φ =
    (S.actionApp ⟨op T⟩).map ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).map φ) := by
  rw [Functor.comp_map, S.actionTrans_app_map]

/-- Generic form: every hypothesis is about variables, so the check never unfolds the
scalar section. -/
private lemma scalarMap_generic
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩}
    (ψ : w₁ ⟶ w₂) (ha : w₁.snd = a) (hb : w₂.snd = b) (hψ : HEq ψ.snd φ)
    (h1 : coordOf w₁ = r)
    (p2 : (S.actionApp ⟨op T⟩).obj w₁ = S.scaleFiberObj r a)
    (p3 : S.scaleFiberObj r b = (S.actionApp ⟨op T⟩).obj w₂) :
    (S.actionApp ⟨op T⟩).map ψ =
      eqToHom (X := (S.actionApp ⟨op T⟩).obj w₁) (Y := S.scaleFiberObj r a) p2 ≫
        S.scaleFiberMap r φ ≫
        eqToHom (X := S.scaleFiberObj r b) (Y := (S.actionApp ⟨op T⟩).obj w₂) p3 := by
  rw [S.actionApp_map]
  subst ha hb
  cases eq_of_heq hψ
  subst h1
  dsimp only [actionApp_obj] at p2 p3 ⊢
  simp only [eqToHom_refl, Category.id_comp]

private lemma scalarMap_raw :
    (S.actionAtScalarIsoRaw T r a).hom ≫ S.scaleFiberMap r φ ≫ (S.actionAtScalarIsoRaw T r b).inv =
      eqToHom (X := (S.actionApp ⟨op T⟩).obj ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).obj a))
          (Y := S.scaleFiberObj r a)
          (congrArg (fun c => S.scaleFiberObj c a) (S.coordOf_scalarSection T r a)) ≫
        S.scaleFiberMap r φ ≫
        eqToHom (X := S.scaleFiberObj r b)
          (Y := (S.actionApp ⟨op T⟩).obj ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).obj b))
          (congrArg (fun c => S.scaleFiberObj c b) (S.coordOf_scalarSection T r b)).symm := by
  rw [S.actionAtScalarIsoRaw_hom, S.actionAtScalarIsoRaw_inv]
  rfl

end scalarSteps

private lemma actionTrans_scalar_map (T : Scheme.{0}) (r : Γ(T, ⊤))
    {a b : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).map φ =
      (S.actionAtScalarIsoRaw T r a).hom ≫ S.scaleFiberMap r φ ≫
        (S.actionAtScalarIsoRaw T r b).inv :=
  (S.scalarMap_step1 T r φ).trans ((S.scalarMap_generic T r φ
    ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).map φ)
    (scalarSectionOnTest_obj_snd _ _ T r a) (scalarSectionOnTest_obj_snd _ _ T r b)
    (heq_of_eq (scalarSectionOnTest_map_snd _ _ T r φ)) (S.coordOf_scalarSection T r a)
    (congrArg (fun c => S.scaleFiberObj c a) (S.coordOf_scalarSection T r a))
    (congrArg (fun c => S.scaleFiberObj c b) (S.coordOf_scalarSection T r b)).symm).trans
    (S.scalarMap_raw T r φ).symm)

lemma actionTrans_scalar_map_mk (T : Scheme.{0}) (r : Γ(T, ⊤)) (g : T ⟶ X)
    {x₁ x₂ : S.Q.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).map ((S.fibFunctor (Over.mk g)).map u) =
      (S.actionAtScalarIsoMk T r g x₁).hom ≫
        (S.fibFunctor (Over.mk g)).map ((S.scaleQ (Over.mk g) r).map u) ≫
        (S.actionAtScalarIsoMk T r g x₂).inv := by
  dsimp only [actionAtScalarIsoMk, Iso.trans_hom, Iso.trans_inv, eqToIso.hom, eqToIso.inv]
  rw [S.actionTrans_scalar_map, S.scaleFiberMap_mk]
  simp only [Category.assoc]

lemma actionAtScalarIsoMk_eqToHom {T : Scheme.{0}} {c₁ c₂ : Γ(T, ⊤)} (hc : c₁ = c₂)
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    eqToHom (congrArg (fun c => (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T c ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj ((S.fibFunctor (Over.mk g)).obj x)) hc) =
      (S.actionAtScalarIsoMk T c₁ g x).hom ≫
      (S.fibFunctor (Over.mk g)).map (eqToHom (congrArg (fun c => (S.scaleQ (Over.mk g) c).obj x) hc)) ≫
      (S.actionAtScalarIsoMk T c₂ g x).inv := by
  subst hc
  simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id]

/-- Two transport-conjugates of arrows that agree up to transport are equal. -/
private lemma eqToHom_conj4_eq_iff_heq {C : Type*} [Category C] {A A₁ B P Q A' P' Q' : C}
    (p₀ : A = A₁) (p : A₁ = P) (M : P ⟶ Q) (r : Q = B)
    (p₀' : A = A') (p' : A' = P') (M' : P' ⟶ Q') (s : Q' = B) :
    eqToHom p₀ ≫ eqToHom p ≫ M ≫ eqToHom r = eqToHom p₀' ≫ eqToHom p' ≫ M' ≫ eqToHom s ↔
      HEq M M' := by
  subst p₀ p r p₀' p'
  cases s
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, heq_iff_eq]

/-- The action functor sends an arrow whose second component is an identity to a transport. -/
private lemma actionApp_map_eqToHom {T : Scheme.{0}} {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩} (ψ : w₁ ⟶ w₂)
    (h : w₁.snd = w₂.snd) (hψ : HEq ψ.snd (𝟙 w₁.snd)) :
    (S.actionApp ⟨op T⟩).map ψ =
      eqToHom ((S.actionApp_obj _ w₁).trans
        ((congrArg (fun c => S.scaleFiberObj c w₁.snd) (S.coordOf_eq ψ)).trans
          ((congrArg (S.scaleFiberObj (coordOf w₂)) h).trans (S.actionApp_obj _ w₂).symm))) := by
  have key : ∀ (c : Γ(T, ⊤)) {b₁ b₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (u : b₁ ⟶ b₂)
      (hb : b₁ = b₂), HEq u (𝟙 b₁) →
      S.scaleFiberMap c u = eqToHom (congrArg (S.scaleFiberObj c) hb) := by
    rintro c b₁ _ u rfl hu
    cases eq_of_heq hu
    exact S.scaleFiberMap_id c b₁
  rw [S.actionApp_map, key _ ψ.snd h hψ, eqToHom_trans]
  rfl

private lemma scalarActionPullbackAt_unfold {T T' : Scheme.{0}} (f : T' ⟶ T) (r : Γ(T, ⊤))
    (z : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans f r
        (restrictSectionOfStackOver S.Z f r) z =
      (S.actionApp ⟨op T'⟩).map ((restrictSectionOfStackOver S.Z f r).hom.app z) ≫
        (S.actionNatObj f.op.toLoc
          ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).obj z)).hom := by
  rw [HodgeAtoms.Cones.scalarActionPullbackAt_eq]
  rfl

lemma scalarActionPullbackAt_mk {T T' : Scheme.{0}} (f : T' ⟶ T) (r : Γ(T, ⊤))
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    scalarActionPullbackAt S.Z.toBase (schemeStackMap (𝟙 X)) S.actionTrans f r
        (restrictSectionOfStackOver S.Z f r) ((S.fibFunctor (Over.mk g)).obj x) =
      (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T' (f.appTop r) ⋙
          (S.actionTrans.app ⟨op T'⟩).toFunctor).map (eqToHom (S.pull_obj_fibFunctor f g x)) ≫
      (S.actionAtScalarIsoMk T' (f.appTop r) (f ≫ g)
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.obj x)).hom ≫
      (S.fibFunctor (Over.mk (f ≫ g))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) r).hom.app x) ≫
      eqToHom (S.pull_obj_fibFunctor f g ((S.scaleQ (Over.mk g) r).obj x)).symm ≫
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
        ((S.actionAtScalarIsoMk T r g x).inv) := by
  rw [S.scalarActionPullbackAt_unfold f r ((S.fibFunctor (Over.mk g)).obj x),
    S.actionApp_map_eqToHom ((restrictSectionOfStackOver S.Z f r).hom.app ((S.fibFunctor (Over.mk g)).obj x))
      rfl (heq_of_eq (restrictSectionOfStackOver_hom_app_snd S.Z f r ((S.fibFunctor (Over.mk g)).obj x))),
    S.actionNatObj_hom f ((scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T r).obj ((S.fibFunctor (Over.mk g)).obj x))
      (S.actionNatObj_hobjL f.op.toLoc _) (S.actionNatObj_hobjR f.op.toLoc _)]
  have hM : ∀ {g' : T ⟶ X} (_hg' : g' = g) (x₀ : S.Q.obj ⟨op (Over.mk g')⟩) (_hx : HEq x₀ x)
      {c : Γ(T, ⊤)} (_hc : c = r),
      HEq ((S.fibFunctor (Over.mk (f ≫ g'))).map
          ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g') ⟶ Over.mk g') c).hom.app x₀))
        ((S.fibFunctor (Over.mk (f ≫ g))).map
          ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g) r).hom.app x)) := by
    rintro _ rfl x₀ hx _ rfl
    cases eq_of_heq hx
    rfl
  rw [eqToHom_map, S.actionAtScalarIsoMk_eq, S.actionAtScalarIsoMk_eq, Iso.trans_hom, Iso.trans_inv,
    eqToIso.hom, eqToIso.inv, S.actionAtScalarIsoRaw_hom, S.actionAtScalarIsoRaw_inv]
  dsimp only [Functor.comp_obj, actionTrans_app_obj, actionApp_obj_T, scalarSectionOnTest_obj_snd,
    Over.mk_left, Over.mk_hom, Opposite.unop_op, Quiver.Hom.unop_op]
  simp only [eqToHom_trans, eqToHom_map]
  erw [eqToHom_conj4_eq_iff_heq]
  refine hM ?_ _ ?_ ?_
  · exact S.fiberBase_mk g x
  · exact S.fiberObj_mk_heq g x
  · exact S.coordOf_scalarSection T r _

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
