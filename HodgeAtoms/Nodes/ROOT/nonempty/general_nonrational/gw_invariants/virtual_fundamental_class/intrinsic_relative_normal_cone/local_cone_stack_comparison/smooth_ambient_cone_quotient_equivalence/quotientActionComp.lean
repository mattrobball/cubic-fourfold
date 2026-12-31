module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.catIsoMkComp
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.single_side_slice_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionNatural
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionId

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

set_option backward.isDefEq.respectTransparency false in

private lemma scaleQRestrictIso_comp_fib {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (g₀ : T₀ ⟶ X) (r : Γ(T₀, ⊤)) (xQ : S.Q.obj ⟨op (Over.mk g₀)⟩) :
    let f1 : Over.mk (f ≫ g₀) ⟶ Over.mk g₀ := Over.homMk f rfl
    let f2 : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀) := Over.homMk g rfl
    let hq1 : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
          ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) (g.appTop (f.appTop r))).obj
            ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj xQ)) =
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
          (((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor ⋙
            S.scaleQ (Over.mk (g ≫ f ≫ g₀)) ((f2 ≫ f1).left.appTop r)).obj xQ) := by
      dsimp only [Functor.comp_obj]
      rw [show f1.op.toLoc ≫ f2.op.toLoc = (f2 ≫ f1).op.toLoc from rfl,
        show g.appTop (f.appTop r) = (f2 ≫ f1).left.appTop r from by
          change g.appTop (f.appTop r) = (g ≫ f).appTop r; rw [Scheme.Hom.comp_appTop]; rfl]
    let hq2 : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
          ((S.scaleQ (Over.mk g₀) r ⋙ (S.Q.map (f2 ≫ f1).op.toLoc).toFunctor).obj xQ) =
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
          ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj ((S.scaleQ (Over.mk g₀) r).obj xQ)) := rfl
    eqToHom hq1 ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQRestrictIso (f2 ≫ f1) r).hom.app xQ) ≫
      eqToHom hq2 ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app ((S.scaleQ (Over.mk g₀) r).obj xQ)) =
    (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) (g.appTop (f.appTop r))).map
          ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app xQ)) ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.scaleQRestrictIso f2 (f.appTop r)).hom.app ((S.Q.map f1.op.toLoc).toFunctor.obj xQ)) ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.Q.map f2.op.toLoc).toFunctor.map ((S.scaleQRestrictIso f1 r).hom.app xQ)) := by
  intro f1 f2 hq1 hq2
  conv_lhs => rhs; rhs; rw [eqToHom_refl, Category.id_comp]
  have h := congrArg (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map (S.scaleQRestrictIso_comp f1 f2 r xQ)
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map] at h
  exact h

lemma actionNat_comp_app_aux {T₀ T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₀) (g : T₂ ⟶ T₁)
    (fg : T₂ ⟶ T₀) (hfg : fg = g ≫ f)
    (g₀ : T₀ ⟶ X) (xQ : S.Q.obj ⟨op (Over.mk g₀)⟩)
    {a : S.Z.X.toSchPseudofunctor.obj ⟨op T₀⟩}
    (ha : (S.fibFunctor (Over.mk g₀)).obj xQ = a)
    {a1' : S.Z.X.toSchPseudofunctor.obj ⟨op T₁⟩}
    (ha1' : a1' = (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)
    {a12' a2' : S.Z.X.toSchPseudofunctor.obj ⟨op T₂⟩}
    (ha12' : a12' = (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj a)
    (ha2' : a2' = (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj a1')
    (u_comp : a12' ⟶ a2')
    (hu_comp : HEq u_comp ((S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app a))
    {g₁' : T₁ ⟶ X} (hg₁' : g₁' = f ≫ g₀)
    (xQ₁ : S.Q.obj ⟨op (Over.mk g₁')⟩)
    (hxQ₁ : HEq xQ₁ ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj xQ))
    (r : Γ(T₀, ⊤)) (r1 : Γ(T₁, ⊤)) (r2 r12 : Γ(T₂, ⊤))
    (hr1 : r1 = f.appTop r) (hr2 : r2 = g.appTop r1) (hr12 : r12 = fg.appTop r)
    (p1 : S.scaleFiberObj r12 a12' =
      (S.fibFunctor (Over.mk (fg ≫ g₀))).obj
        ((S.scaleQ (Over.mk (fg ≫ g₀)) (fg.appTop r)).obj
          ((S.Q.map (Over.homMk fg rfl : Over.mk (fg ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj xQ)))
    (p1R : (S.fibFunctor (Over.mk (fg ≫ g₀))).obj
        ((S.Q.map (Over.homMk fg rfl : Over.mk (fg ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g₀) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj (S.scaleFiberObj r a))
    (p2 : S.scaleFiberObj r12 a2' = S.scaleFiberObj r2 a2')
    (p3 : S.scaleFiberObj r2 a2' =
      (S.fibFunctor (Over.mk (g ≫ g₁'))).obj
        ((S.scaleQ (Over.mk (g ≫ g₁')) (g.appTop r1)).obj
          ((S.Q.map (Over.homMk g rfl : Over.mk (g ≫ g₁') ⟶ Over.mk g₁').op.toLoc).toFunctor.obj xQ₁)))
    (p3R : (S.fibFunctor (Over.mk (g ≫ g₁'))).obj
        ((S.Q.map (Over.homMk g rfl : Over.mk (g ≫ g₁') ⟶ Over.mk g₁').op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g₁') r1).obj xQ₁)) =
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj (S.scaleFiberObj r1 a1'))
    (p4 : S.scaleFiberObj r1 a1' =
      (S.fibFunctor (Over.mk (f ≫ g₀))).obj
        ((S.scaleQ (Over.mk (f ≫ g₀)) (f.appTop r)).obj
          ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj xQ)))
    (p4R : (S.fibFunctor (Over.mk (f ≫ g₀))).obj
        ((S.Q.map (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀).op.toLoc).toFunctor.obj
          ((S.scaleQ (Over.mk g₀) r).obj xQ)) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.scaleFiberObj r a)) :
    (eqToHom p1 ≫
        (S.fibFunctor (Over.mk (fg ≫ g₀))).map
          ((S.scaleQRestrictIso (Over.homMk fg rfl : Over.mk (fg ≫ g₀) ⟶ Over.mk g₀) r).hom.app xQ) ≫
        eqToHom p1R) ≫
      (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        (S.scaleFiberObj r a) =
    (S.scaleFiberMap r12 u_comp ≫ eqToHom p2) ≫
      (eqToHom p3 ≫
        (S.fibFunctor (Over.mk (g ≫ g₁'))).map
          ((S.scaleQRestrictIso (Over.homMk g rfl : Over.mk (g ≫ g₁') ⟶ Over.mk g₁') r1).hom.app xQ₁) ≫
        eqToHom p3R) ≫
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToHom p4 ≫
          (S.fibFunctor (Over.mk (f ≫ g₀))).map
            ((S.scaleQRestrictIso (Over.homMk f rfl : Over.mk (f ≫ g₀) ⟶ Over.mk g₀) r).hom.app xQ) ≫
          eqToHom p4R) := by
  subst hfg
  subst ha1'; subst ha12'; subst ha2'; cases eq_of_heq hu_comp
  subst ha; subst hg₁'; cases eq_of_heq hxQ₁; subst r1; subst r2; subst r12
  let f1 : Over.mk (f ≫ g₀) ⟶ Over.mk g₀ := Over.homMk f rfl
  let f2 : Over.mk (g ≫ f ≫ g₀) ⟶ Over.mk (f ≫ g₀) := Over.homMk g rfl
  let f12 : Over.mk ((g ≫ f) ≫ g₀) ⟶ Over.mk g₀ := Over.homMk (g ≫ f) rfl
  have hCompR := S.scaleQRestrictIso_comp f1 f2 r xQ
  have hassoc : (g ≫ f) ≫ g₀ = g ≫ f ≫ g₀ := Category.assoc _ _ _
  have hrcomp : g.appTop (f.appTop r) = (g ≫ f).appTop r := by
    rw [Scheme.Hom.comp_appTop]; rfl
  have hqcomp : ∀ (y : S.Q.obj ⟨op (Over.mk g₀)⟩),
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj ((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor.obj y) =
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj y) :=
    fun _ => rfl
  have hdom_gen : ∀ (y : S.Q.obj ⟨op (Over.mk g₀)⟩),
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj y) =
        (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          ((S.fibFunctor (Over.mk g₀)).obj y) := by
    intro y
    rw [← hqcomp y, show f.op.toLoc ≫ g.op.toLoc = (g ≫ f).op.toLoc from rfl,
      S.pull_obj_fibFunctor (g ≫ f) g₀ y]
    have hsub : ∀ (g₂ : T₂ ⟶ X) (hg₂ : g₂ = g ≫ f ≫ g₀)
        (f' : Over.mk g₂ ⟶ Over.mk g₀) (hf' : f'.left = g ≫ f),
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj ((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor.obj y) =
        (S.fibFunctor (Over.mk g₂)).obj ((S.Q.map f'.op.toLoc).toFunctor.obj y) := by
      intro g₂ hg₂ f' hf'; subst hg₂
      have hfEq : f' = f2 ≫ f1 := by ext1; exact hf'
      subst hfEq; rfl
    exact hsub ((g ≫ f) ≫ g₀) hassoc f12 rfl
  have hcod_gen : ∀ (y : S.Q.obj ⟨op (Over.mk g₀)⟩),
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
          ((S.Q.map f2.op.toLoc).toFunctor.obj ((S.Q.map f1.op.toLoc).toFunctor.obj y)) =
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibFunctor (Over.mk g₀)).obj y)) := by
    intro y
    rw [S.pull_obj_fibFunctor f g₀ y, S.pull_obj_fibFunctor g (f ≫ g₀)]
  have hdom1 := hdom_gen xQ
  have hdom2 := hdom_gen ((S.scaleQ (Over.mk g₀) r).obj xQ)
  have hcod1 := hcod_gen xQ
  have hcod2 := hcod_gen ((S.scaleQ (Over.mk g₀) r).obj xQ)
  have hmapComp1 := S.mapComp_fibFunctor f g g₀ xQ hdom1 hcod1
  have hmapComp2 := S.mapComp_fibFunctor f g g₀ ((S.scaleQ (Over.mk g₀) r).obj xQ) hdom2 hcod2
  have hscale_eqToHom : ∀ {b₁ b₂ : S.Z.X.toSchPseudofunctor.obj ⟨op T₂⟩} (hb : b₁ = b₂) (s : Γ(T₂, ⊤)),
      S.scaleFiberMap s (eqToHom hb) = eqToHom (congrArg (S.scaleFiberObj s) hb) := by
    rintro b₁ _ rfl s; exact S.scaleFiberMap_id s b₁
  have hdom1_scale : S.scaleFiberObj ((g ≫ f).appTop r)
        ((S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj xQ)) =
      S.scaleFiberObj ((g ≫ f).appTop r)
        ((S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          ((S.fibFunctor (Over.mk g₀)).obj xQ)) :=
    congrArg (S.scaleFiberObj ((g ≫ f).appTop r)) hdom1
  apply (Iso.cancel_iso_hom_left (eqToIso hdom1_scale) _ _).mp
  dsimp only [eqToIso.hom]
  have hmapComp2' : (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
        (S.scaleFiberObj r ((S.fibFunctor (Over.mk g₀)).obj xQ)) =
      eqToHom (congrArg (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          (S.scaleFiberObj_mk g₀ r xQ)) ≫
        eqToHom hdom2.symm ≫
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
          ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app ((S.scaleQ (Over.mk g₀) r).obj xQ)) ≫
        eqToHom hcod2 ≫
        eqToHom (congrArg (fun a => (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) (S.scaleFiberObj_mk g₀ r xQ).symm) := by
    have hnat := (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.naturality
      (eqToHom (S.scaleFiberObj_mk g₀ r xQ))
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_map, CategoryTheory.eqToHom_map] at hnat
    have hinv : (S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((S.fibFunctor (Over.mk g₀)).obj ((S.scaleQ (Over.mk g₀) r).obj xQ)) =
        eqToHom hdom2.symm ≫
          (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
            ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app ((S.scaleQ (Over.mk g₀) r).obj xQ)) ≫
          eqToHom hcod2 := by
      dsimp only [f1, f2]
      rw [← hmapComp2, ← Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.id_comp]
    have hstep := congrArg (· ≫ eqToHom (congrArg (fun a => (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
      ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) (S.scaleFiberObj_mk g₀ r xQ).symm)) hnat
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at hstep
    rw [← hstep, hinv, Category.assoc, Category.assoc]
  have hq1' : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) ((g ≫ f).appTop r)).obj
          ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj xQ)) =
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        (((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor ⋙
          S.scaleQ (Over.mk (g ≫ f ≫ g₀)) ((f2 ≫ f1).left.appTop r)).obj xQ) := rfl
  have hq2' : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.scaleQ (Over.mk g₀) r ⋙ (S.Q.map (f2 ≫ f1).op.toLoc).toFunctor).obj xQ) =
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj ((S.scaleQ (Over.mk g₀) r).obj xQ)) := rfl
  have hcomm : eqToHom hdom1_scale ≫ eqToHom p1 ≫
      (S.fibFunctor (Over.mk ((g ≫ f) ≫ g₀))).map ((S.scaleQRestrictIso f12 r).hom.app xQ) ≫
      eqToHom p1R ≫ eqToHom (congrArg (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          (S.scaleFiberObj_mk g₀ r xQ)) ≫ eqToHom hdom2.symm =
      eqToHom (S.scaleFiberObj_mk (g ≫ f ≫ g₀) ((g ≫ f).appTop r) _) ≫
      eqToHom hq1' ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQRestrictIso (f2 ≫ f1) r).hom.app xQ) ≫
      eqToHom hq2' := by
    have hsub : ∀ (g₂ : T₂ ⟶ X) (hg₂ : g₂ = g ≫ f ≫ g₀)
        (f' : Over.mk g₂ ⟶ Over.mk g₀) (hf' : f'.left = g ≫ f)
        (h1 : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
            (((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor ⋙
              S.scaleQ (Over.mk (g ≫ f ≫ g₀)) ((f2 ≫ f1).left.appTop r)).obj xQ) =
          (S.fibFunctor (Over.mk g₂)).obj
            (((S.Q.map f'.op.toLoc).toFunctor ⋙
              S.scaleQ (Over.mk g₂) (f'.left.appTop r)).obj xQ))
        (h2 : (S.fibFunctor (Over.mk g₂)).obj
            ((S.scaleQ (Over.mk g₀) r ⋙ (S.Q.map f'.op.toLoc).toFunctor).obj xQ) =
          (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
            ((S.scaleQ (Over.mk g₀) r ⋙ (S.Q.map (f2 ≫ f1).op.toLoc).toFunctor).obj xQ)),
        eqToHom h1 ≫
          (S.fibFunctor (Over.mk g₂)).map ((S.scaleQRestrictIso f' r).hom.app xQ) ≫
          eqToHom h2 =
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQRestrictIso (f2 ≫ f1) r).hom.app xQ) := by
      intro g₂ hg₂ f' hf' h1 h2
      subst hg₂
      have hfEq : f' = f2 ≫ f1 := by ext1; exact hf'
      subst hfEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    have hstep := hsub ((g ≫ f) ≫ g₀) hassoc f12 rfl
    exact rebaseRestriction hdom1_scale p1 ((S.fibFunctor (Over.mk ((g ≫ f) ≫ g₀))).map ((S.scaleQRestrictIso f12 r).hom.app xQ)) p1R
      (congrArg (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
        (S.scaleFiberObj_mk g₀ r xQ)) hdom2.symm
      (S.scaleFiberObj_mk (g ≫ f ≫ g₀) ((g ≫ f).appTop r) _) hq1' ((S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQRestrictIso (f2 ≫ f1) r).hom.app xQ)) hq2' hstep
  have hRHS1 : eqToHom hdom1_scale ≫
      S.scaleFiberMap ((g ≫ f).appTop r)
        ((S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((S.fibFunctor (Over.mk g₀)).obj xQ)) ≫
      eqToHom p2 ≫ eqToHom p3 =
      eqToHom (S.scaleFiberObj_mk (g ≫ f ≫ g₀) ((g ≫ f).appTop r) _) ≫
      eqToHom (congrArg (fun c => (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
        ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c).obj ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj xQ))) hrcomp.symm) ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) (g.appTop (f.appTop r))).map
          ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app xQ)) := by
    rw [← Category.assoc (eqToHom hdom1_scale), ← hscale_eqToHom hdom1, ← S.scaleFiberMap_comp, hmapComp1,
      S.scaleFiberMap_comp, hscale_eqToHom hcod1, S.scaleFiberMap_mk]
    simp only [Category.assoc, eqToHom_trans]
    have htr : ∀ {c₁ c₂ : Γ(T₂, ⊤)} (hc : c₁ = c₂)
        (q : (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
            ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c₁).obj
              ((S.Q.map f2.op.toLoc).toFunctor.obj ((S.Q.map f1.op.toLoc).toFunctor.obj xQ))) =
          (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
            ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c₂).obj
              ((S.Q.map f2.op.toLoc).toFunctor.obj ((S.Q.map f1.op.toLoc).toFunctor.obj xQ)))),
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
            ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c₁).map
              ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app xQ)) ≫
          eqToHom q =
        eqToHom (congrArg (fun c => (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).obj
            ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c).obj ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj xQ))) hc) ≫
        (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
            ((S.scaleQ (Over.mk (g ≫ f ≫ g₀)) c₂).map
              ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app xQ)) := by
      rintro c₁ _ rfl q
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
    rw [htr hrcomp.symm]
  have hRHS2 : eqToHom p3R ≫
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToHom p4 ≫
          (S.fibFunctor (Over.mk (f ≫ g₀))).map ((S.scaleQRestrictIso f1 r).hom.app xQ) ≫
          eqToHom p4R) =
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.Q.map f2.op.toLoc).toFunctor.map ((S.scaleQRestrictIso f1 r).hom.app xQ)) ≫
      eqToHom hcod2 ≫
      eqToHom (congrArg (fun a => (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) (S.scaleFiberObj_mk g₀ r xQ).symm) := by
    dsimp only [f2]
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.eqToHom_map, CategoryTheory.eqToHom_map,
      S.pull_map_fibFunctor g (f ≫ g₀)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
  rw [hmapComp2']
  simp only [Category.assoc]
  have hLHS_rew : eqToHom hdom1_scale ≫ eqToHom p1 ≫
      (S.fibFunctor (Over.mk ((g ≫ f) ≫ g₀))).map ((S.scaleQRestrictIso f12 r).hom.app xQ) ≫
      eqToHom p1R ≫ eqToHom (congrArg (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
          (S.scaleFiberObj_mk g₀ r xQ)) ≫ eqToHom hdom2.symm ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app ((S.scaleQ (Over.mk g₀) r).obj xQ)) ≫
      eqToHom hcod2 ≫
      eqToHom (congrArg (fun a => (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) (S.scaleFiberObj_mk g₀ r xQ).symm) =
      (eqToHom hdom1_scale ≫ eqToHom p1 ≫
        (S.fibFunctor (Over.mk ((g ≫ f) ≫ g₀))).map ((S.scaleQRestrictIso f12 r).hom.app xQ) ≫
        eqToHom p1R ≫ eqToHom (congrArg (S.Z.X.toSchPseudofunctor.map (f.op.toLoc ≫ g.op.toLoc)).toFunctor.obj
            (S.scaleFiberObj_mk g₀ r xQ)) ≫ eqToHom hdom2.symm) ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app ((S.scaleQ (Over.mk g₀) r).obj xQ)) ≫
      eqToHom hcod2 ≫
      eqToHom (congrArg (fun a => (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj a)) (S.scaleFiberObj_mk g₀ r xQ).symm) := by
    simp only [Category.assoc]
  rw [hLHS_rew, hcomm, Category.assoc]
  have hRHS_rew : eqToHom hdom1_scale ≫
      S.scaleFiberMap ((g ≫ f).appTop r)
        ((S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
          ((S.fibFunctor (Over.mk g₀)).obj xQ)) ≫
      eqToHom p2 ≫ eqToHom p3 ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.scaleQRestrictIso f2 (f.appTop r)).hom.app ((S.Q.map f1.op.toLoc).toFunctor.obj xQ)) ≫
      eqToHom p3R ≫
      (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
        (eqToHom p4 ≫
          (S.fibFunctor (Over.mk (f ≫ g₀))).map ((S.scaleQRestrictIso f1 r).hom.app xQ) ≫
          eqToHom p4R) =
      (eqToHom hdom1_scale ≫
        S.scaleFiberMap ((g ≫ f).appTop r)
          ((S.Z.X.toSchPseudofunctor.mapComp f.op.toLoc g.op.toLoc).hom.toNatTrans.app
            ((S.fibFunctor (Over.mk g₀)).obj xQ)) ≫
        eqToHom p2 ≫ eqToHom p3) ≫
      (S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map
        ((S.scaleQRestrictIso f2 (f.appTop r)).hom.app ((S.Q.map f1.op.toLoc).toFunctor.obj xQ)) ≫
      (eqToHom p3R ≫
        (S.Z.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          (eqToHom p4 ≫
            (S.fibFunctor (Over.mk (f ≫ g₀))).map ((S.scaleQRestrictIso f1 r).hom.app xQ) ≫
            eqToHom p4R)) := by
    simp only [Category.assoc]
  rw [hRHS_rew, hRHS1, hRHS2]
  have h3 := S.scaleQRestrictIso_comp_fib f g g₀ r xQ
  dsimp only at h3
  simp only [Category.assoc]
  rw [← Category.assoc ((S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQ _ _).map _)),
    ← Category.assoc ((S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQ _ _).map _) ≫ _),
    Category.assoc ((S.fibFunctor (Over.mk (g ≫ f ≫ g₀))).map ((S.scaleQ _ _).map _)),
    ← h3]
  simp only [Category.assoc, eqToHom_trans_assoc]
  dsimp only [f1, f2]



end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
