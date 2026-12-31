module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientZeroSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver.api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.api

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

def liftFromFibre {T : Scheme.{0}}
    (D : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ → Sort*)
    (d : ∀ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), D ((S.fibFunctor (Over.mk g)).obj x))
    (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) : D a :=
  (S.fiber_mk_eta a) ▸ d (S.fiberBase a) (S.fiberObj a)

lemma liftFromFibre_mk {T : Scheme.{0}}
    (D : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ → Sort*)
    (d : ∀ (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩), D ((S.fibFunctor (Over.mk g)).obj x))
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    S.liftFromFibre D d ((S.fibFunctor (Over.mk g)).obj x) = d g x := by
  have h : ∀ (g' : T ⟶ X) (_ : g' = g) (x' : S.Q.obj ⟨op (Over.mk g')⟩) (_ : HEq x' x)
      (p : (S.fibFunctor (Over.mk g')).obj x' = (S.fibFunctor (Over.mk g)).obj x),
      (p ▸ d g' x' : D ((S.fibFunctor (Over.mk g)).obj x)) = d g x := by
    rintro _ rfl x' hx p
    cases eq_of_heq hx
    rfl
  exact h _ (S.fiberBase_mk g x) _ (S.fiberObj_mk_heq g x) (S.fiber_mk_eta _)

private def quotientUnitObj (T : Scheme.{0}) (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    a ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 1 ⋙
      (S.actionTrans.app ⟨op T⟩).toFunctor).obj a :=
  S.liftFromFibre (T := T) (fun a =>
        a ≅ (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 1 ⋙
          (S.actionTrans.app ⟨op T⟩).toFunctor).obj a)
    (fun g x =>
      (S.fibFunctor (Over.mk g)).mapIso ((S.scaleQUnitIso (Over.mk g)).app x) ≪≫
        (S.actionAtScalarIsoMk T 1 g x).symm) a

private lemma quotientUnitObj_hom_mk (T : Scheme.{0}) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitObj T ((S.fibFunctor (Over.mk g)).obj x)).hom =
      (S.fibFunctor (Over.mk g)).map ((S.scaleQUnitIso (Over.mk g)).hom.app x) ≫
        (S.actionAtScalarIsoMk T 1 g x).inv := by
  unfold quotientUnitObj
  rw [S.liftFromFibre_mk]
  rfl

set_option backward.isDefEq.respectTransparency false in
private lemma quotientUnitObj_inv_mk (T : Scheme.{0}) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitObj T ((S.fibFunctor (Over.mk g)).obj x)).inv =
      (S.actionAtScalarIsoMk T 1 g x).hom ≫
        (S.fibFunctor (Over.mk g)).map ((S.scaleQUnitIso (Over.mk g)).inv.app x) := by
  unfold quotientUnitObj
  rw [S.liftFromFibre_mk]
  rfl

def quotientUnitIso (T : Scheme.{0}) :
    𝟭 (S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) ≅
      scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 1 ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor :=
  NatIso.ofComponents (S.quotientUnitObj T) (fun {a b} φ => by
    obtain ⟨g₁, x₁, rfl⟩ := S.fiber_exists_eq a
    obtain ⟨g₂, x₂, rfl⟩ := S.fiber_exists_eq b
    have hg : g₁ = g₂ :=
      (S.fiberBase_mk g₁ x₁).symm.trans ((S.fiberBase_eq_of_hom φ).trans (S.fiberBase_mk g₂ x₂))
    subst hg
    let u := S.fiberHom φ
    have hφ : φ = (S.fibFunctor (Over.mk g₁)).map u := (S.fibFunctor_map_fiberHom φ).symm
    have hnat := congrArg (S.fibFunctor (Over.mk g₁)).map
      ((S.scaleQUnitIso (Over.mk g₁)).hom.naturality u)
    simp only [CategoryTheory.Functor.map_comp, Functor.id_map] at hnat
    dsimp only [Functor.id_map]
    rw [hφ, S.quotientUnitObj_hom_mk, S.quotientUnitObj_hom_mk, S.actionTrans_scalar_map_mk]
    simp only [Category.assoc]
    rw [← Category.assoc ((S.actionAtScalarIsoMk T 1 g₁ x₁).inv), Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc ((S.fibFunctor (Over.mk g₁)).map u), hnat, Category.assoc])

private def quotientZeroObj (T : Scheme.{0}) (a : S.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 0 ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor).obj a ≅
      ((S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor).obj a :=
  S.liftFromFibre (T := T) (fun a =>
        (scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 0 ⋙
            (S.actionTrans.app ⟨op T⟩).toFunctor).obj a ≅
          ((S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor).obj a)
    (fun g x =>
      S.actionAtScalarIsoMk T 0 g x ≪≫
        (S.fibFunctor (Over.mk g)).mapIso ((S.scaleQZeroIso (Over.mk g)).app x) ≪≫
        eqToIso (((congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
          (S.toBase_fibFunctor_obj g x)).trans (S.zeroSectionTrans_obj g)).symm)) a

private lemma quotientZeroObj_hom_mk (T : Scheme.{0}) (g : T ⟶ X)
    (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientZeroObj T ((S.fibFunctor (Over.mk g)).obj x)).hom =
      (S.actionAtScalarIsoMk T 0 g x).hom ≫
        (S.fibFunctor (Over.mk g)).map ((S.scaleQZeroIso (Over.mk g)).hom.app x) ≫
        eqToHom (congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
          (S.toBase_fibFunctor_obj g x) |>.trans (S.zeroSectionTrans_obj g)).symm := by
  unfold quotientZeroObj
  rw [S.liftFromFibre_mk]
  rfl

def quotientZeroIso (T : Scheme.{0}) :
    scalarSectionOnTest S.Z.toBase (schemeStackMap (𝟙 X)) T 0 ⋙
        (S.actionTrans.app ⟨op T⟩).toFunctor ≅
      (S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor :=
  NatIso.ofComponents (S.quotientZeroObj T) (fun {a b} φ => by
    obtain ⟨g₁, x₁, rfl⟩ := S.fiber_exists_eq a
    obtain ⟨g₂, x₂, rfl⟩ := S.fiber_exists_eq b
    have hg : g₁ = g₂ :=
      (S.fiberBase_mk g₁ x₁).symm.trans ((S.fiberBase_eq_of_hom φ).trans (S.fiberBase_mk g₂ x₂))
    subst hg
    let u := S.fiberHom φ
    have hφ : φ = (S.fibFunctor (Over.mk g₁)).map u := (S.fibFunctor_map_fiberHom φ).symm
    have hnat := congrArg (S.fibFunctor (Over.mk g₁)).map
      ((S.scaleQZeroIso (Over.mk g₁)).hom.naturality u)
    simp only [CategoryTheory.Functor.map_comp, Functor.const_obj_map] at hnat
    have hbase : ((S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor).map φ =
        eqToHom (congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj (S.toBase_fibFunctor_obj g₁ x₁) |>.trans (S.zeroSectionTrans_obj g₁)) ≫
        eqToHom (congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj (S.toBase_fibFunctor_obj g₁ x₂) |>.trans (S.zeroSectionTrans_obj g₁)).symm := by
      have hsub : (S.Z.toBase.app ⟨op T⟩).toFunctor.map φ =
          eqToHom ((S.toBase_fibFunctor_obj g₁ x₁).trans (S.toBase_fibFunctor_obj g₁ x₂).symm) :=
        schemeStack_hom_subsingleton ⟨op T⟩ _ _ _ _
      change (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.map ((S.Z.toBase.app ⟨op T⟩).toFunctor.map φ) = _
      rw [hsub, CategoryTheory.eqToHom_map, eqToHom_trans]
    rw [hbase, hφ, S.quotientZeroObj_hom_mk, S.quotientZeroObj_hom_mk,
      S.actionTrans_scalar_map_mk]
    simp only [Category.assoc]
    rw [← Category.assoc ((S.actionAtScalarIsoMk T 0 g₁ x₂).inv), Iso.inv_hom_id, Category.id_comp,
      ← Category.assoc ((S.fibFunctor (Over.mk g₁)).map ((S.scaleQ (Over.mk g₁) 0).map u)),
      hnat]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
    simp only [eqToHom_trans])

lemma quotientUnitIso_hom_app_mk (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitIso T).hom.app ((S.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk g)).map ((S.scaleQUnitIso (Over.mk g)).hom.app x) ≫
        (S.actionAtScalarIsoMk T 1 g x).inv := by
  dsimp only [quotientUnitIso, NatIso.ofComponents_hom_app]
  exact S.quotientUnitObj_hom_mk T g x

lemma quotientUnitIso_inv_app_mk (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientUnitIso T).inv.app ((S.fibFunctor (Over.mk g)).obj x) =
      (S.actionAtScalarIsoMk T 1 g x).hom ≫
        (S.fibFunctor (Over.mk g)).map ((S.scaleQUnitIso (Over.mk g)).inv.app x) := by
  dsimp only [quotientUnitIso, NatIso.ofComponents_inv_app]
  exact S.quotientUnitObj_inv_mk T g x

lemma quotientZeroIso_hom_app_mk (T : Scheme.{0}) (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩) :
    (S.quotientZeroIso T).hom.app ((S.fibFunctor (Over.mk g)).obj x) =
      (S.actionAtScalarIsoMk T 0 g x).hom ≫
        (S.fibFunctor (Over.mk g)).map ((S.scaleQZeroIso (Over.mk g)).hom.app x) ≫
        eqToHom (congrArg (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
          (S.toBase_fibFunctor_obj g x) |>.trans (S.zeroSectionTrans_obj g)).symm := by
  dsimp only [quotientZeroIso, NatIso.ofComponents_hom_app]
  exact S.quotientZeroObj_hom_mk T g x

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
