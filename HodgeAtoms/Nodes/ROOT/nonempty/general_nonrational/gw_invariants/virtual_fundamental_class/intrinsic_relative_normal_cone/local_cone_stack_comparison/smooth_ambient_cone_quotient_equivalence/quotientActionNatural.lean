module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.catIsoMkComp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action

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

lemma coordOf_eq {V : LocallyDiscrete Scheme.{0}ᵒᵖ}
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V}
    (φ : w₁ ⟶ w₂) : coordOf w₁ = coordOf w₂ := by
  rw [normalActionScalarCoordinate_eq, normalActionScalarCoordinate_eq]
  exact congrArg (fun m => m.appTop (AffineSpace.coord X PUnit.unit))
    (schemeStackHom_eq φ.fst.fst)


lemma actionDomain_map_obj_snd {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (u : V ⟶ V')
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map u).toFunctor.obj w).snd =
      (S.Z.X.toSchPseudofunctor.map u).toFunctor.obj w.snd :=
  HodgeAtoms.twoFibreProduct_map_obj_snd _ S.Z.toBase u.as w


lemma coordOf_pull {V V' : LocallyDiscrete Scheme.{0}ᵒᵖ} (f : V ⟶ V')
    (w : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj V) :
    coordOf
        (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f).toFunctor.obj w) =
      f.as.unop.appTop (coordOf w) := by
  rw [normalActionScalarCoordinate_eq, normalActionScalarCoordinate_eq]
  change (f.as.unop ≫ schemeStackObj w.fst.fst).appTop (AffineSpace.coord X PUnit.unit) = _
  rw [Scheme.Hom.comp_appTop]
  rfl


private lemma actionNat_natural_aux {T T' : Scheme.{0}} (f : T' ⟶ T)
    {g₁ g₂ : T ⟶ X} (hg : g₁ = g₂)
    {x₁ : S.Q.obj ⟨op (Over.mk g₁)⟩} {x₂ : S.Q.obj ⟨op (Over.mk g₂)⟩}
    {a₁ a₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩}
    (ha₁ : (S.fibFunctor (Over.mk g₁)).obj x₁ = a₁)
    (ha₂ : (S.fibFunctor (Over.mk g₂)).obj x₂ = a₂)
    (φsnd : a₁ ⟶ a₂)
    {a₁' a₂' : S.Z.X.toSchPseudofunctor.obj ⟨op T'⟩}
    (ha₁' : a₁' = (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a₁)
    (ha₂' : a₂' = (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a₂)
    (φ'snd : a₁' ⟶ a₂')
    (hφ' : HEq φ'snd ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φsnd))
    {r₁ r₂ : Γ(T, ⊤)} (hr : r₁ = r₂)
    {r₁' r₂' : Γ(T', ⊤)} (hr₁' : r₁' = f.appTop r₁) (hr₂' : r₂' = f.appTop r₂)
    (p1 : S.scaleFiberObj r₁' a₂' = S.scaleFiberObj r₂' a₂')
    (p2 : S.scaleFiberObj r₂' a₂' =
      (S.fibFunctor (Over.mk (f ≫ g₂))).obj
        ((S.scaleQ (Over.mk (f ≫ g₂)) (f.appTop r₂)).obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₂) ⟶ Over.mk g₂).op.toLoc).toFunctor.obj x₂)))
    (p2R : (S.fibFunctor (Over.mk (f ≫ g₂))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₂) ⟶ Over.mk g₂).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g₂) r₂).obj x₂)) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.scaleFiberObj r₂ a₂))
    (p3 : S.scaleFiberObj r₁' a₁' =
      (S.fibFunctor (Over.mk (f ≫ g₁))).obj
        ((S.scaleQ (Over.mk (f ≫ g₁)) (f.appTop r₁)).obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₁) ⟶ Over.mk g₁).op.toLoc).toFunctor.obj x₁)))
    (p3R : (S.fibFunctor (Over.mk (f ≫ g₁))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₁) ⟶ Over.mk g₁).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g₁) r₁).obj x₁)) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.scaleFiberObj r₁ a₁))
    (p4 : S.scaleFiberObj r₁ a₂ = S.scaleFiberObj r₂ a₂) :
    (S.scaleFiberMap r₁' φ'snd ≫ eqToHom p1) ≫
      (eqToHom p2 ≫ (S.fibFunctor (Over.mk (f ≫ g₂))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g₂) ⟶ Over.mk g₂) r₂).hom.app x₂) ≫
        eqToHom p2R) =
    (eqToHom p3 ≫ (S.fibFunctor (Over.mk (f ≫ g₁))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g₁) ⟶ Over.mk g₁) r₁).hom.app x₁) ≫
        eqToHom p3R) ≫
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (S.scaleFiberMap r₁ φsnd ≫ eqToHom p4) := by
  subst ha₁'; subst ha₂'; cases eq_of_heq hφ'
  subst hg; subst ha₁; subst ha₂; subst hr; subst r₁'; subst r₂'
  let u : x₁ ⟶ x₂ := S.fiberHom φsnd
  have hφ : φsnd = (S.fibFunctor (Over.mk g₁)).map u := (S.fibFunctor_map_fiberHom φsnd).symm
  rw [hφ]
  have hscale_eqToHom : ∀ {b₁ b₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T'⟩} (hb : b₁ = b₂) (s : Γ(T', ⊤)),
      S.scaleFiberMap s (eqToHom hb) = eqToHom (congrArg (S.scaleFiberObj s) hb) := by
    rintro b₁ _ rfl s; exact S.scaleFiberMap_id s b₁
  simp only [eqToHom_refl, Category.comp_id]
  rw [S.pull_map_fibFunctor f g₁ u, S.scaleFiberMap_comp, S.scaleFiberMap_comp,
    hscale_eqToHom, hscale_eqToHom, S.scaleFiberMap_mk, S.scaleFiberMap_mk,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
    S.pull_map_fibFunctor f g₁ ((S.scaleQ (Over.mk g₁) r₁).map u)]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  have hnat := congrArg (S.fibFunctor (Over.mk (f ≫ g₁))).map
    ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g₁) ⟶ Over.mk g₁) r₁).hom.naturality u)
  simp only [CategoryTheory.Functor.map_comp, Functor.comp_map, Over.homMk_left] at hnat
  rw [← Category.assoc ((S.fibFunctor (Over.mk (f ≫ g₁))).map ((S.scaleQ _ _).map _)), hnat,
    Category.assoc]

lemma actionNat_natural_components {T T' : Scheme.{0}} (f : T' ⟶ T)
    {a₁ a₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩}
    (φsnd : a₁ ⟶ a₂)
    {a₁' a₂' : S.Z.X.toSchPseudofunctor.obj ⟨op T'⟩}
    (ha₁' : a₁' = (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a₁)
    (ha₂' : a₂' = (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a₂)
    (φ'snd : a₁' ⟶ a₂')
    (hφ' : HEq φ'snd ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φsnd))
    {r₁ r₂ : Γ(T, ⊤)} (hr : r₁ = r₂)
    {r₁' r₂' : Γ(T', ⊤)} (hr₁' : r₁' = f.appTop r₁) (hr₂' : r₂' = f.appTop r₂)
    (p1 : S.scaleFiberObj r₁' a₂' = S.scaleFiberObj r₂' a₂')
    (p2 : S.scaleFiberObj r₂' a₂' =
      (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₂)))).obj
        ((S.scaleQ (Over.mk (f ≫ (S.fiberBase a₂))) (f.appTop r₂)).obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₂)) ⟶ Over.mk (S.fiberBase a₂)).op.toLoc).toFunctor.obj (S.fiberObj a₂))))
    (p2R : (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₂)))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₂)) ⟶ Over.mk (S.fiberBase a₂)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase a₂)) r₂).obj (S.fiberObj a₂))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.scaleFiberObj r₂ a₂))
    (p3 : S.scaleFiberObj r₁' a₁' =
      (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₁)))).obj
        ((S.scaleQ (Over.mk (f ≫ (S.fiberBase a₁))) (f.appTop r₁)).obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₁)) ⟶ Over.mk (S.fiberBase a₁)).op.toLoc).toFunctor.obj (S.fiberObj a₁))))
    (p3R : (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₁)))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₁)) ⟶ Over.mk (S.fiberBase a₁)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase a₁)) r₁).obj (S.fiberObj a₁))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.scaleFiberObj r₁ a₁))
    (p4 : S.scaleFiberObj r₁ a₂ = S.scaleFiberObj r₂ a₂) :
    (S.scaleFiberMap r₁' φ'snd ≫ eqToHom p1) ≫
      (eqToHom p2 ≫ (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₂)))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₂)) ⟶ Over.mk (S.fiberBase a₂)) r₂).hom.app (S.fiberObj a₂)) ≫
        eqToHom p2R) =
    (eqToHom p3 ≫ (S.fibFunctor (Over.mk (f ≫ (S.fiberBase a₁)))).map
        ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ (S.fiberBase a₁)) ⟶ Over.mk (S.fiberBase a₁)) r₁).hom.app (S.fiberObj a₁)) ≫
        eqToHom p3R) ≫
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (S.scaleFiberMap r₁ φsnd ≫ eqToHom p4) := by
  exact S.actionNat_natural_aux f (S.fiberBase_eq_of_hom φsnd)
    (S.fiber_mk_eta a₁) (S.fiber_mk_eta a₂) φsnd ha₁' ha₂' φ'snd hφ'
    hr hr₁' hr₂' p1 p2 p2R p3 p3R p4

lemma actionNat_natural_expanded {T T' : Scheme.{0}} (f₀ : T' ⟶ T)
    {w₁ w₂ : (actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).obj ⟨op T⟩}
    (φ : w₁ ⟶ w₂) :
    ∀ (p1 : S.scaleFiberObj (T := T') (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁)) (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂).snd = S.scaleFiberObj (T := T') (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂)) (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂).snd)
    (p4 : S.scaleFiberObj (T := T) (coordOf w₁) w₂.snd = S.scaleFiberObj (T := T) (coordOf w₂) w₂.snd)
    (p2 : S.scaleFiberObj (T := T') (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂)) (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂).snd =
      (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₂.snd)))).obj
        ((S.scaleQ (Over.mk (f₀ ≫ (S.fiberBase w₂.snd))) (f₀.appTop (coordOf w₂))).obj
          ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₂.snd)) ⟶ Over.mk (S.fiberBase w₂.snd)).op.toLoc).toFunctor.obj (S.fiberObj w₂.snd))))
    (p2R : (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₂.snd)))).obj
        ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₂.snd)) ⟶ Over.mk (S.fiberBase w₂.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w₂.snd)) (coordOf w₂)).obj (S.fiberObj w₂.snd))) =
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj (S.scaleFiberObj (T := T) (coordOf w₂) w₂.snd))
    (p3 : S.scaleFiberObj (T := T') (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁)) (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁).snd =
      (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₁.snd)))).obj
        ((S.scaleQ (Over.mk (f₀ ≫ (S.fiberBase w₁.snd))) (f₀.appTop (coordOf w₁))).obj
          ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₁.snd)) ⟶ Over.mk (S.fiberBase w₁.snd)).op.toLoc).toFunctor.obj (S.fiberObj w₁.snd))))
    (p3R : (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₁.snd)))).obj
        ((S.Q.map (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₁.snd)) ⟶ Over.mk (S.fiberBase w₁.snd)).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk (S.fiberBase w₁.snd)) (coordOf w₁)).obj (S.fiberObj w₁.snd))) =
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj (S.scaleFiberObj (T := T) (coordOf w₁) w₁.snd)),
    (S.scaleFiberMap (T := T') (coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁)) (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.map φ).snd ≫ eqToHom p1) ≫
      (eqToHom p2 ≫ (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₂.snd)))).map
        ((S.scaleQRestrictIso (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₂.snd)) ⟶ Over.mk (S.fiberBase w₂.snd)) (coordOf w₂)).hom.app (S.fiberObj w₂.snd)) ≫
        eqToHom p2R) =
    (eqToHom p3 ≫ (S.fibFunctor (Over.mk (f₀ ≫ (S.fiberBase w₁.snd)))).map
        ((S.scaleQRestrictIso (Over.homMk f₀ rfl : Over.mk (f₀ ≫ (S.fiberBase w₁.snd)) ⟶ Over.mk (S.fiberBase w₁.snd)) (coordOf w₁)).hom.app (S.fiberObj w₁.snd)) ≫
        eqToHom p3R) ≫
      (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.map (S.scaleFiberMap (T := T) (coordOf w₁) φ.snd ≫ eqToHom p4) := by
  intro hp1 hp4 p2 p2R p3 p3R
  have hsc1 := S.coordOf_pull f₀.op.toLoc w₁
  have hsc2 := S.coordOf_pull f₀.op.toLoc w₂
  have ha₁' : (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁).snd = (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w₁.snd :=
    S.actionDomain_map_obj_snd f₀.op.toLoc w₁
  have ha₂' : (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂).snd = (S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj w₂.snd :=
    S.actionDomain_map_obj_snd f₀.op.toLoc w₂
  have hφ' : HEq (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.map φ).snd
      ((S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.map φ.snd) :=
    by as_aux_lemma => exact heq_of_eq (twoFibreProductMap_map_snd _ _ f₀.op.toLoc φ)
  have hh := S.actionNat_natural_components f₀
    (a₁ := w₁.snd) (a₂ := w₂.snd) (a₁' := (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁).snd) (a₂' := (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂).snd)
    (r₁ := coordOf w₁) (r₂ := coordOf w₂) (r₁' := coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₁)) (r₂' := coordOf (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.obj w₂))
    φ.snd ha₁' ha₂' (((actionDomain (schemeStack X) S.Z.X S.Z.toBase (schemeStackMap (𝟙 X))).map f₀.op.toLoc).toFunctor.map φ).snd hφ' (S.coordOf_eq φ) hsc1 hsc2
  have hCore := hh hp1 p2 p2R p3 p3R hp4
  with_reducible_and_instances exact hCore



end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
