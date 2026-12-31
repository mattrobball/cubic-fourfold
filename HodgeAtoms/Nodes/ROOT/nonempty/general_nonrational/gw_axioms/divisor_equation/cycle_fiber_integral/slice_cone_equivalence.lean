module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_strong_trans.liftStrongTrans_api
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift_unlift_strong_trans
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift.catULift_map_api
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.lift_strong_trans_iso
public import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import TauCeti.CategoryTheory.Discrete.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace HodgeAtoms.Stack

private theorem pb_chase {Z : Type*} [Category* Z] {a b c d e f a' b' : Z} {P : a ⟶ b} {s' : b ⟶ c} {s : a ⟶ d}
    {x : d ⟶ c} {m' : c ⟶ e} {t' : e ⟶ f} {m : d ⟶ a'} {t : a' ⟶ b'} {Q : b' ⟶ f} {y : a' ⟶ e}
    [Epi s] [Mono t'] (h1 : P ≫ s' = s ≫ x) (h2 : y ≫ t' = t ≫ Q)
    (hw : P ≫ s' ≫ m' ≫ t' = (s ≫ m ≫ t) ≫ Q) : x ≫ m' = m ≫ y := by
  rw [← cancel_epi s, ← cancel_mono t']
  simp only [Category.assoc] at hw ⊢
  rw [← reassoc_of% h1, hw, h2]

section Cat
variable {X₀ Y₀ Z₀ X Y Z : Type*} [Category* X₀] [Category* Y₀] [Category* Z₀]
  [Category* X] [Category* Y] [Category* Z]
  {p₀ : X₀ ⥤ Z₀} {q₀ : Y₀ ⥤ Z₀} {p : X ⥤ Z} {q : Y ⥤ Z}
  (iX : X₀ ⥤ X) (iY : Y₀ ⥤ Y) (iZ : Z₀ ⥤ Z)
  (α : iX ⋙ p ≅ p₀ ⋙ iZ) (β : iY ⋙ q ≅ q₀ ⋙ iZ)

private def pbMap : CategoricalPullback p₀ q₀ ⥤ CategoricalPullback p q where
  obj w := ⟨iX.obj w.fst, iY.obj w.snd,
    α.app w.fst ≪≫ iZ.mapIso w.iso ≪≫ (β.app w.snd).symm⟩
  map {w w'} u := ⟨iX.map u.fst, iY.map u.snd, by
    have h1 := α.hom.naturality u.fst
    have h2 := β.inv.naturality u.snd
    have h3 := congrArg iZ.map u.w
    simp only [Functor.comp_map, Functor.map_comp] at h1 h2 h3
    simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv,
      Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h3, h2]⟩
  map_id w := CategoricalPullback.hom_ext (iX.map_id _) (iY.map_id _)
  map_comp u v := CategoricalPullback.hom_ext (iX.map_comp _ _) (iY.map_comp _ _)

private theorem pbMap_faithful [iX.Faithful] [iY.Faithful] : (pbMap iX iY iZ α β).Faithful where
  map_injective h := CategoricalPullback.hom_ext
    (iX.map_injective (congrArg (fun k => k.fst) h))
    (iY.map_injective (congrArg (fun k => k.snd) h))

private theorem pbMap_full [iX.Full] [iY.Full] [iZ.Faithful] : (pbMap iX iY iZ α β).Full where
  map_surjective {w w'} u := by
    obtain ⟨a, ha⟩ := iX.map_surjective u.fst
    obtain ⟨b, hb⟩ := iY.map_surjective u.snd
    refine ⟨⟨a, b, ?_⟩, CategoricalPullback.hom_ext ha hb⟩
    apply iZ.map_injective
    have hw : p.map u.fst ≫ α.hom.app w'.fst ≫ iZ.map w'.iso.hom ≫ β.inv.app w'.snd =
        (α.hom.app w.fst ≫ iZ.map w.iso.hom ≫ β.inv.app w.snd) ≫ q.map u.snd := u.w
    rw [← ha, ← hb] at hw
    rw [iZ.map_comp, iZ.map_comp]
    exact pb_chase (α.hom.naturality a) (β.inv.naturality b) hw

private theorem pbMap_hit [iZ.Full] [iZ.Faithful] (y : CategoricalPullback p q)
    (a : X₀) (b : Y₀) (s : iX.obj a ≅ y.fst) (t : iY.obj b ≅ y.snd) :
    ∃ w, Nonempty ((pbMap iX iY iZ α β).obj w ≅ y) := by
  let m : p₀.obj a ≅ q₀.obj b := iZ.preimageIso
    ((α.app a).symm ≪≫ p.mapIso s ≪≫ y.iso ≪≫ (q.mapIso t).symm ≪≫ β.app b)
  refine ⟨⟨a, b, m⟩, ⟨CategoricalPullback.mkIso s t ?_⟩⟩
  change p.map s.hom ≫ y.iso.hom =
    (α.hom.app a ≫ iZ.map m.hom ≫ β.inv.app b) ≫ q.map t.hom
  simp [m, ← Functor.map_comp]
end Cat

section Slice
variable {S : Scheme.{0}} {F₀ G₀ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}} (T C : Over S)

abbrev absS (S : Scheme.{0}) : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
  (Over.forget S).op.toPseudofunctor

private def repIncl (T : Over S) :
    Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor :=
  Pseudofunctor.yonedaPullbackObj.{1} ((absS S).comp (schemeStack T.left).toSchPseudofunctor) T
    (⟨⟨𝟙 T.left⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op T.left⟩)

variable (p₀ : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶ F₀) (q₀ : G₀ ⟶ F₀)

private lemma repIncl_app_obj (C : Over S) (B : Over S) (c : B ⟶ C) :
    ((repIncl (S := S) C).app ⟨op B⟩).toFunctor.obj
        (⟨⟨c⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) =
      (⟨⟨c.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op B.left⟩) := by
  change ((Pseudofunctor.yonedaPullbackObj.{1}
      ((absS S).comp (schemeStack C.left).toSchPseudofunctor) C
      (⟨⟨𝟙 C.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op C.left⟩)).app ⟨op B⟩).toFunctor.obj
        (⟨⟨c⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) =
      (⟨⟨c.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op B.left⟩)
  rw [Pseudofunctor.yonedaPullbackObj_app,
    Pseudofunctor.yonedaPullbackApp_toFunctor_obj]
  rw [show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B)
        (⟨⟨c⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) = c from rfl]
  have hcomp : ((absS S).comp (schemeStack C.left).toSchPseudofunctor).map c.op.toLoc =
      (schemeStack C.left).toSchPseudofunctor.map c.left.op.toLoc := rfl
  rw [hcomp]
  change ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).map c.left.op.toLoc).toFunctor.obj
      (⟨⟨𝟙 C.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).obj ⟨op C.left⟩) =
    (⟨⟨c.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).obj ⟨op B.left⟩)
  rw [Pseudofunctor.ofPresheaf_map_obj]
  rfl

private def liftCompAppIso {A B D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ B) (b : B ⟶ D) (x : LocallyDiscrete (Over S)ᵒᵖ) :
    (liftStrongTrans.{1} a ≫ liftStrongTrans.{1} b).app x ≅
      (liftStrongTrans.{1} (a ≫ b)).app x := by
  apply Cat.Hom.isoMk
  refine NatIso.ofComponents (fun _ => Iso.refl _) ?_
  intro z z' f
  simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  rfl

private lemma liftCompAppIso_hom_app {A B D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ B) (b : B ⟶ D) (x : LocallyDiscrete (Over S)ᵒᵖ)
    (z : ((A.comp catULift.{1}).obj x)) :
    ((liftCompAppIso a b x).hom.toNatTrans.app z) = 𝟙 _ := by
  rfl

private def liftComp {A B D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ B) (b : B ⟶ D) :
    liftStrongTrans.{1} a ≫ liftStrongTrans.{1} b ≅ liftStrongTrans.{1} (a ≫ b) :=
  Pseudofunctor.StrongTrans.isoMk (fun x => liftCompAppIso a b x) (by
    intro x y f
    ext z
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      liftCompAppIso_hom_app, Cat.Hom.comp_obj, Cat.Hom.comp_toFunctor,
      CategoryTheory.Functor.comp_obj, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id]
    apply ULift.ext
    rw [liftStrongTrans_naturality_hom_down (a ≫ b) f z]
    have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app
      (liftStrongTrans.{1} a) (liftStrongTrans.{1} b) f z
    rw [hcomp]
    rw [catULift_comp_down D y]
    have h1 : (((liftStrongTrans.{1} b).app y).toFunctor.map
        (((liftStrongTrans.{1} a).naturality f).hom.toNatTrans.app z)).down =
        (b.app y).toFunctor.map
          ((((liftStrongTrans.{1} a).naturality f).hom.toNatTrans.app z).down) := by
      simpa only [liftStrongTrans_app] using congrArg ULift.down
        (catULift_map_map (b.app y)
          (((liftStrongTrans.{1} a).naturality f).hom.toNatTrans.app z))
    rw [h1, liftStrongTrans_naturality_hom_down a f z,
      liftStrongTrans_naturality_hom_down b f]
    change ((a ≫ b).naturality f).hom.toNatTrans.app z =
      (b.app y).toFunctor.map ((a.naturality f).hom.toNatTrans.app z) ≫
        (b.naturality f).hom.toNatTrans.app ((a.app x).toFunctor.obj z)
    rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app a b f z])

private lemma liftComp_hom_app {A B D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ B) (b : B ⟶ D) (x : LocallyDiscrete (Over S)ᵒᵖ)
    (z : ((A.comp catULift.{1}).obj x)) :
    (((liftComp a b).hom.as.app x).toNatTrans.app z) = 𝟙 _ := by
  change (liftCompAppIso a b x).hom.toNatTrans.app z = 𝟙 _
  exact liftCompAppIso_hom_app a b x z

private lemma liftComp_inv_app {A B D : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (a : A ⟶ B) (b : B ⟶ D) (x : LocallyDiscrete (Over S)ᵒᵖ)
    (z : ((A.comp catULift.{1}).obj x)) :
    (((liftComp a b).inv.as.app x).toNatTrans.app z) = 𝟙 _ := by
  change (liftCompAppIso a b x).inv.toNatTrans.app z = 𝟙 _
  have hcomp : ((liftCompAppIso a b x).inv.toNatTrans.app z) = 𝟙 _ := by
    have h := congrArg (fun m : Cat.Hom₂ _ _ => m.toNatTrans.app z)
      (liftCompAppIso a b x).inv_hom_id
    simp only [Cat.Hom₂.comp_app, Cat.Hom₂.id_app] at h
    rw [liftCompAppIso_hom_app] at h
    simpa using h
  exact hcomp

private lemma liftStrongTransIso_hom_app_eq {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{0, 1}} {η ξ : F ⟶ G} (α : η ≅ ξ) (t : B)
    (x : (F.comp catULift.{1}).obj t) :
    (((liftStrongTransIso α).hom.as.app t).toNatTrans.app x) =
      ULift.up ((α.hom.as.app t).toNatTrans.app (ULiftHom.objDown.{1, 1} x)) := by
  dsimp only [liftStrongTransIso, Pseudofunctor.StrongTrans.isoMk]
  rw [PrelaxFunctor.map₂Iso_hom, catULift_map₂_app]

universe v u

private lemma strongIsoApp_hom_toNatTrans_app {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{v, u}} {η ξ : F ⟶ G} (e : η ≅ ξ) (a : B)
    (x : (F.obj a)) :
    ((Pseudofunctor.StrongTrans.isoApp e a).hom.toNatTrans.app x) =
      (e.hom.as.app a).toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.isoApp_hom]

private lemma strongIsoApp_inv_toNatTrans_app {B : Type*} [Bicategory B]
    {F G : B ⥤ᵖ Cat.{v, u}} {η ξ : F ⟶ G} (e : η ≅ ξ) (a : B)
    (x : (F.obj a)) :
    ((Pseudofunctor.StrongTrans.isoApp e a).inv.toNatTrans.app x) =
      (e.inv.as.app a).toNatTrans.app x := by
  rw [Pseudofunctor.StrongTrans.isoApp_inv]

private def curveTheta
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀) :
    (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀) ≫ cl) ≅
      ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀) ≫ eF) ≫ u) :=
  whiskerLeftIso _ c ≪≫ liftComp _ _ ≪≫
    liftStrongTransIso (TauCeti.Stack.twoFiberProduct.iso.{1, 0} p₀ q₀) ≪≫
    (liftComp _ _).symm ≪≫ whiskerLeftIso _ θe.symm ≪≫ (α_ _ _ _).symm

private theorem curveTheta_hom_app
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀)
    (B : Over S) (z : ((TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).comp catULift.{1}).obj ⟨op B⟩) :
    (((curveTheta (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c).hom.as.app ⟨op B⟩).toNatTrans.app z) =
      (c.hom.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.fst) ≫
        ULift.up z.iso.hom ≫
        (θe.inv.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.snd) := by
  simp only [curveTheta, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    whiskerLeftIso_hom,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app, Cat.whiskerLeft_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    CategoryTheory.Cat.associator_hom, CategoryTheory.Cat.associator_inv,
    Cat.Hom₂.id_app, Category.comp_id, Category.id_comp]
  simp only [liftComp_hom_app, liftComp_inv_app,
    liftStrongTransIso_hom_app_eq,
    TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    Category.id_comp, Category.comp_id]
  simp only [liftStrongTrans_app, catULift_map_toFunctor, Functor.comp_obj,
    ULiftHom.down_obj, ULiftHom.up_obj, ULiftHom.objDown, ULiftHom.objUp]
  simp only [CategoryTheory.Functor.comp_obj, Cat.Hom.comp_toFunctor, Cat.Hom.comp_obj,
    Category.comp_id, Category.id_comp]
  simp only [catULift_map_toFunctor, CategoryTheory.Functor.comp_obj,
    ULiftHom.down_obj, ULiftHom.up_obj, ULiftHom.objDown, ULiftHom.objUp,
    Category.comp_id, Category.id_comp]
  erw [Category.comp_id]
  rfl

private def curveCone
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀) :
    (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).comp catULift.{1} ⟶
      TauCeti.Stack.twoFiberProduct.{0, 1} cl u :=
  twoFibreProductLift.{1, 0} _ _
    (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀))
    (liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀) ≫ eF)
    (curveTheta (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c)

private lemma curveCone_app_obj_iso_hom
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀)
    (B : Over S) (z : ((TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).comp catULift.{1}).obj ⟨op B⟩) :
    (((curveCone (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c).app ⟨op B⟩).toFunctor.obj z).iso.hom =
      (c.hom.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.fst) ≫
        ULift.up z.iso.hom ≫
        (θe.inv.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.snd) := by
  simp only [curveCone, twoFibreProductLift,
    TauCeti.Stack.twoFiberProduct.lift_app_toFunctor,
    TauCeti.Stack.twoFiberProduct.liftApp_obj_iso,
    TauCeti.Stack.twoFiberProduct.liftIso_hom]
  exact curveTheta_hom_app (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c B z

private def sliceTheta
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    {iB : F₀ ⟶ (absS S).comp (sliceExtension F₀)}
    {iC : G₀ ⟶ (absS S).comp (sliceExtension G₀)}
    (f : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F₀)
    (g : sliceExtension G₀ ⟶ sliceExtension F₀)
    (ip : iT ≫ (absS S).whiskerLeft f ≅ p₀ ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft g ≅ q₀ ≫ iB) :
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀ ≫ iT) ≫ (absS S).whiskerLeft f ≅
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀ ≫ iC) ≫ (absS S).whiskerLeft g :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ip ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso.{1, 0} p₀ q₀) iB ≪≫
    α_ _ _ _ ≪≫ whiskerLeftIso _ iq.symm ≪≫ (α_ _ _ _).symm

private def sliceCone
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    {iB : F₀ ⟶ (absS S).comp (sliceExtension F₀)}
    {iC : G₀ ⟶ (absS S).comp (sliceExtension G₀)}
    (f : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F₀)
    (g : sliceExtension G₀ ⟶ sliceExtension F₀)
    (ip : iT ≫ (absS S).whiskerLeft f ≅ p₀ ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft g ≅ q₀ ≫ iB) :
    TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀ ⟶
      TauCeti.Stack.twoFiberProduct.{1, 0}
        ((absS S).whiskerLeft f) ((absS S).whiskerLeft g) :=
  twoFibreProductLift.{0, 1} _ _
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀ ≫ iT)
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀ ≫ iC)
    (sliceTheta (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq)

private lemma sliceTheta_hom_app
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    {iB : F₀ ⟶ (absS S).comp (sliceExtension F₀)}
    {iC : G₀ ⟶ (absS S).comp (sliceExtension G₀)}
    (f : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F₀)
    (g : sliceExtension G₀ ⟶ sliceExtension F₀)
    (ip : iT ≫ (absS S).whiskerLeft f ≅ p₀ ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft g ≅ q₀ ≫ iB)
    (B : Over S) (z : (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).obj ⟨op B⟩) :
    (((sliceTheta (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq).hom.as.app ⟨op B⟩).toNatTrans.app z) =
      (ip.hom.as.app ⟨op B⟩).toNatTrans.app z.fst ≫
        (iB.app ⟨op B⟩).toFunctor.map z.iso.hom ≫
        (iq.inv.as.app ⟨op B⟩).toNatTrans.app z.snd := by
  simp only [sliceTheta, Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app,
    whiskerLeftIso_hom, whiskerRightIso_hom,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Pseudofunctor.StrongTrans.associator_hom_as_app,
    Pseudofunctor.StrongTrans.associator_inv_as_app,
    CategoryTheory.Cat.associator_hom, CategoryTheory.Cat.associator_inv,
    Cat.Hom₂.id_app, Category.comp_id, Category.id_comp]
  simp only [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
    Category.id_comp, Category.comp_id]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  rfl

private lemma sliceCone_app_obj_iso_hom
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    {iB : F₀ ⟶ (absS S).comp (sliceExtension F₀)}
    {iC : G₀ ⟶ (absS S).comp (sliceExtension G₀)}
    (f : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F₀)
    (g : sliceExtension G₀ ⟶ sliceExtension F₀)
    (ip : iT ≫ (absS S).whiskerLeft f ≅ p₀ ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft g ≅ q₀ ≫ iB)
    (B : Over S)
    (z : (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).obj ⟨op B⟩) :
    (((sliceCone (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq).app ⟨op B⟩).toFunctor.obj z).iso.hom =
      (ip.hom.as.app ⟨op B⟩).toNatTrans.app z.fst ≫
        (iB.app ⟨op B⟩).toFunctor.map z.iso.hom ≫
        (iq.inv.as.app ⟨op B⟩).toNatTrans.app z.snd := by
  have h := twoFibreProductLift_app_obj_iso_hom
    (f := (absS S).whiskerLeft f) (g := (absS S).whiskerLeft g)
    (A := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀ ≫ iT)
    (B := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀ ≫ iC)
    (θ := sliceTheta (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq)
    ⟨op B⟩ z
  rw [sliceTheta_hom_app] at h
  simpa only [sliceCone, eqToHom_refl, Category.id_comp, Category.comp_id] using h

private instance isDiscrete_uliftHom {C : Type*} [Category* C] [IsDiscrete C] :
    IsDiscrete (ULiftHom C) where
  subsingleton X Y := ⟨fun f g => by
    apply ULift.ext
    exact Subsingleton.elim f.down g.down⟩
  eq_of_hom f := IsDiscrete.eq_of_hom (C := C) f.down

private theorem curveCone_app_isEquivalence
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀)
    (hF : ∀ B : Over S, (eF.app ⟨op B⟩).toFunctor.IsEquivalence)
    (B : Over S) :
    ((curveCone (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c).app ⟨op B⟩).toFunctor.IsEquivalence := by
  let W0 := TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀
  let T_B := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩
  let F0_B := F₀.obj ⟨op B⟩
  let G0_B := G₀.obj ⟨op B⟩
  let U_B := U.obj ⟨op B⟩
  let p0B : T_B ⥤ F0_B := (p₀.app ⟨op B⟩).toFunctor
  let q0B : G0_B ⥤ F0_B := (q₀.app ⟨op B⟩).toFunctor
  let clB : ULiftHom.{1} T_B ⥤ ULiftHom.{1} F0_B := (cl.app ⟨op B⟩).toFunctor
  let uB : U_B ⥤ ULiftHom.{1} F0_B := (u.app ⟨op B⟩).toFunctor
  let eFB : ULiftHom.{1} G0_B ⥤ U_B := (eF.app ⟨op B⟩).toFunctor
  let iX : T_B ⥤ ULiftHom.{1} T_B := ULiftHom.up
  let iY : G0_B ⥤ U_B := (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B) ⋙ eFB
  let iZ : F0_B ⥤ ULiftHom.{1} F0_B := ULiftHom.up
  let hc_iso : clB ≅ ((liftStrongTrans.{1} p₀).app ⟨op B⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op B⟩)
  let hθ_iso : eFB ⋙ uB ≅ ((liftStrongTrans.{1} q₀).app ⟨op B⟩).toFunctor :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θe ⟨op B⟩)
  let α : iX ⋙ clB ≅ p0B ⋙ iZ :=
    Functor.isoWhiskerLeft iX hc_iso
  let β : iY ⋙ uB ≅ q0B ⋙ iZ :=
    Functor.associator (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B) eFB uB ≪≫
      Functor.isoWhiskerLeft (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B) hθ_iso
  have hUpT : (ULiftHom.up : T_B ⥤ ULiftHom.{1} T_B).IsEquivalence :=
    (ULiftHom.equiv (C := T_B)).isEquivalence_functor
  have hUpG : (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).IsEquivalence :=
    (ULiftHom.equiv (C := G0_B)).isEquivalence_functor
  have hUpF : (ULiftHom.up : F0_B ⥤ ULiftHom.{1} F0_B).IsEquivalence :=
    (ULiftHom.equiv (C := F0_B)).isEquivalence_functor
  have hEqFB : eFB.IsEquivalence := hF B
  haveI : iX.Full := hUpT.full
  haveI : iX.Faithful := hUpT.faithful
  haveI : iZ.Full := hUpF.full
  haveI : iZ.Faithful := hUpF.faithful
  haveI : (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).Full := hUpG.full
  haveI : (ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).Faithful := hUpG.faithful
  haveI : eFB.Full := hEqFB.full
  haveI : eFB.Faithful := hEqFB.faithful
  haveI hIYFull : iY.Full :=
    Functor.Full.mk (fun {x y} f => by
      obtain ⟨b, hb⟩ := hEqFB.full.map_surjective f
      obtain ⟨a, ha⟩ := hUpG.full.map_surjective b
      refine ⟨a, ?_⟩
      change eFB.map ((ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).map a) = f
      rw [ha, hb])
  haveI hIYFaith : iY.Faithful :=
    Functor.Faithful.mk (fun {x y} f g h => by
      change eFB.map ((ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).map f) =
          eFB.map ((ULiftHom.up : G0_B ⥤ ULiftHom.{1} G0_B).map g) at h
      exact hUpG.faithful.map_injective (hEqFB.faithful.map_injective h))
  have hα : ∀ x : T_B, (α.app x).hom =
      (c.hom.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} x) := by
    intro x
    change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c ⟨op B⟩)).hom.app
      (iX.obj x)) = _
    rw [Cat.Hom.toNatIso_hom]
    exact strongIsoApp_hom_toNatTrans_app (e := c)
      (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := iX.obj x)
  have hβ : ∀ y : G0_B, (β.app y).inv =
      (θe.inv.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} y) := by
    intro y
    dsimp only [β]
    simp only [Iso.trans_inv, Iso.app_inv, Functor.isoWhiskerLeft_inv,
      NatTrans.comp_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    dsimp only [hθ_iso]
    rw [Cat.Hom.toNatIso_inv]
    exact strongIsoApp_inv_toNatTrans_app (e := θe)
      (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := ULiftHom.objUp.{1, 1} y)
  have hpb_iso : ∀ z : ULiftHom.{1} (W0.obj ⟨op B⟩),
      ((pbMap iX iY iZ α β).obj (ULiftHom.down.obj z)).iso.hom =
        (c.hom.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.fst) ≫
          ULift.up z.iso.hom ≫
          (θe.inv.as.app ⟨op B⟩).toNatTrans.app (ULiftHom.objUp.{1, 1} z.snd) := by
    intro z
    change (α.app z.fst).hom ≫ iZ.map z.iso.hom ≫ (β.app z.snd).inv = _
    rw [hα, hβ]
    rfl
  let pb := pbMap iX iY iZ α β
  have hpbFaith : pb.Faithful := pbMap_faithful iX iY iZ α β
  have hpbFull : pb.Full := pbMap_full iX iY iZ α β
  have hpbEss : pb.EssSurj := by
    refine ⟨fun y => ?_⟩
    haveI : (eF.app ⟨op B⟩).toFunctor.EssSurj := (hF B).essSurj
    let a : T_B := ULiftHom.objDown y.fst
    let b : G0_B := eFB.objPreimage y.snd
    have hs : iX.obj a ≅ y.fst := Iso.refl _
    have ht : iY.obj b ≅ y.snd := by
      change eFB.obj (ULiftHom.objUp.{1, 1} (ULiftHom.objDown (eFB.objPreimage y.snd))) ≅ y.snd
      exact eFB.objObjPreimageIso y.snd
    exact pbMap_hit iX iY iZ α β y a b hs ht
  have hpbEq : pb.IsEquivalence :=
    { faithful := hpbFaith, full := hpbFull, essSurj := hpbEss }
  haveI hpbEqI : pb.IsEquivalence := hpbEq
  let downLift : ULiftHom.{1} ↑(W0.obj ⟨op B⟩) ⥤ ↑(W0.obj ⟨op B⟩) := ULiftHom.down
  haveI hDown : downLift.IsEquivalence :=
    (ULiftHom.equiv (C := ↑(W0.obj ⟨op B⟩))).isEquivalence_inverse
  let pbLifted : (↑(((W0.comp catULift.{1}).obj ⟨op B⟩))) ⥤
      (↑((TauCeti.Stack.twoFiberProduct.{0, 1} cl u).obj ⟨op B⟩)) :=
    downLift ⋙ pb
  haveI hDownPb : pbLifted.IsEquivalence :=
    Functor.isEquivalence_trans downLift pb
  have hIso : ((curveCone (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c).app ⟨op B⟩).toFunctor ≅
      pbLifted := by
    refine NatIso.ofComponents (fun z => ?_) (fun {z z'} h => ?_)
    · refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
      change ((pbMap iX iY iZ α β).obj (ULiftHom.down.obj z)).iso.hom =
        (((curveCone (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c).app ⟨op B⟩).toFunctor.obj z).iso.hom
      rw [curveCone_app_obj_iso_hom]
      exact hpb_iso z
    · apply CategoricalPullback.hom_ext
      · rw [CategoricalPullback.comp_fst]
        conv_rhs => rw [CategoricalPullback.comp_fst]
        simp only [CategoricalPullback.mkIso_hom_fst, Iso.refl_hom,
          Category.id_comp, Category.comp_id]
        rfl
      · rw [CategoricalPullback.comp_snd]
        conv_rhs => rw [CategoricalPullback.comp_snd]
        simp only [CategoricalPullback.mkIso_hom_snd, Iso.refl_hom,
          Category.id_comp, Category.comp_id]
        rfl
  exact Functor.isEquivalence_of_iso hIso.symm

private theorem isEquivalence_of_catULift_map {C D : Cat.{0, 1}} (F : C ⟶ D)
    (G : catULift.{1}.obj C ⟶ catULift.{1}.obj D) (e : catULift.{1}.map F ≅ G)
    (hG : G.toFunctor.IsEquivalence) : F.toFunctor.IsEquivalence := by
  have : (catULift.{1}.map F).toFunctor.IsEquivalence :=
    Functor.isEquivalence_of_iso (Cat.Hom.toNatIso e).symm
  have : (ULiftHom.up : C ⥤ ULiftHom.{1} C).IsEquivalence :=
    (ULiftHom.equiv (C := C)).isEquivalence_functor
  have : (ULiftHom.down : ULiftHom.{1} D ⥤ D).IsEquivalence :=
    (ULiftHom.equiv (C := D)).isEquivalence_inverse
  let L : ULiftHom.{1} C ⥤ ULiftHom.{1} D := (catULift.{1}.map F).toFunctor
  have : L.IsEquivalence := ‹(catULift.{1}.map F).toFunctor.IsEquivalence›
  change (ULiftHom.up ⋙ L ⋙ ULiftHom.down).IsEquivalence
  infer_instance

theorem exists_universal_slice_cone {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    (cl : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).comp catULift.{1} ⟶ F₀.comp catULift.{1})
    (u : U ⟶ F₀.comp catULift.{1}) (eF : G₀.comp catULift.{1} ⟶ U)
    (θe : eF ≫ u ≅ liftStrongTrans.{1} q₀) (c : cl ≅ liftStrongTrans.{1} p₀)
    (hF : ∀ B : Over S, (eF.app ⟨op B⟩).toFunctor.IsEquivalence)
    (ε : TauCeti.Stack.twoFiberProduct.{0, 1} cl u ⟶
      (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).comp catULift.{1})
    (hε : ∀ B : Over S, (ε.app ⟨op B⟩).toFunctor.IsEquivalence) :
    ∃ w : (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).obj ⟨op C⟩,
      (∀ B : Over S, ((Pseudofunctor.yonedaPullbackObj.{1}
        (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀) C w).app ⟨op B⟩).toFunctor.IsEquivalence) ∧
      ∃ x : (TauCeti.Stack.twoFiberProduct.{0, 1} cl u).obj ⟨op C⟩,
        x.fst = ULiftHom.objUp.{1, 1} w.fst ∧
        x.snd = (eF.app ⟨op C⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} w.snd) ∧
        (ε.app ⟨op C⟩).toFunctor.obj x = ULiftHom.objUp.{1, 1} ⟨⟨𝟙 C⟩⟩ := by
  let W0 := TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀
  let cc := curveCone (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c
  have hcone : ∀ B : Over S, (cc.app ⟨op B⟩).toFunctor.IsEquivalence :=
    fun B => curveCone_app_isEquivalence (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c hF B
  let χ := cc ≫ ε
  have hχ : ∀ B : Over S, (χ.app ⟨op B⟩).toFunctor.IsEquivalence := by
    intro B
    have h1 : (cc.app ⟨op B⟩).toFunctor.IsEquivalence := hcone B
    have h2 : (ε.app ⟨op B⟩).toFunctor.IsEquivalence := hε B
    change ((cc.app ⟨op B⟩ ≫ ε.app ⟨op B⟩).toFunctor).IsEquivalence
    rw [Cat.Hom.comp_toFunctor]
    infer_instance
  let y₀ : ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).comp catULift.{1}).obj ⟨op C⟩ :=
    ULiftHom.objUp.{1, 1} (⟨⟨𝟙 C⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op C⟩)
  haveI : (χ.app ⟨op C⟩).toFunctor.IsEquivalence := hχ C
  haveI : (χ.app ⟨op C⟩).toFunctor.EssSurj := (hχ C).essSurj
  let wlift := (χ.app ⟨op C⟩).toFunctor.objPreimage y₀
  let w : W0.obj ⟨op C⟩ := ULiftHom.objDown wlift
  let x : (TauCeti.Stack.twoFiberProduct.{0, 1} cl u).obj ⟨op C⟩ :=
    (cc.app ⟨op C⟩).toFunctor.obj wlift
  have hxpre : (χ.app ⟨op C⟩).toFunctor.obj wlift ≅ y₀ :=
    (χ.app ⟨op C⟩).toFunctor.objObjPreimageIso y₀
  have hx_eq : (χ.app ⟨op C⟩).toFunctor.obj wlift = y₀ := by
    haveI hDisc : IsDiscrete (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).comp catULift.{1}).obj ⟨op C⟩) := by
      change IsDiscrete (ULiftHom.{1} ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op C⟩))
      infer_instance
    exact IsDiscrete.eq_of_hom (C := _) hxpre.hom
  have hx1 : x.fst = ULiftHom.objUp.{1, 1} w.fst := by
    have hfst : x.fst =
        ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀)).app ⟨op C⟩).toFunctor.obj
          wlift :=
      twoFibreProductLift_app_obj_fst (f := cl) (g := u)
        (A := liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀))
        (B := liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀) ≫ eF)
        (θ := curveTheta (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c)
        ⟨op C⟩ wlift
    rw [hfst]
    simp only [liftStrongTrans_app, catULift_map_toFunctor, Functor.comp_obj,
      ULiftHom.down_obj, ULiftHom.up_obj, ULiftHom.objDown, ULiftHom.objUp]
    rfl
  have hx2 : x.snd = (eF.app ⟨op C⟩).toFunctor.obj (ULiftHom.objUp.{1, 1} w.snd) := by
    have hsnd : x.snd =
        ((liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀) ≫ eF).app ⟨op C⟩).toFunctor.obj
          wlift :=
      twoFibreProductLift_app_obj_snd (f := cl) (g := u)
        (A := liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p₀ q₀))
        (B := liftStrongTrans.{1} (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p₀ q₀) ≫ eF)
        (θ := curveTheta (T := T) (p₀ := p₀) (q₀ := q₀) cl u eF θe c)
        ⟨op C⟩ wlift
    rw [hsnd]
    simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, liftStrongTrans_app,
      catULift_map_toFunctor, ULiftHom.down_obj, ULiftHom.up_obj, ULiftHom.objDown, ULiftHom.objUp]
    rfl
  have hy : (ε.app ⟨op C⟩).toFunctor.obj x = ULiftHom.objUp.{1, 1} ⟨⟨𝟙 C⟩⟩ := by
    have hcomp : (χ.app ⟨op C⟩).toFunctor.obj wlift =
        (ε.app ⟨op C⟩).toFunctor.obj x := rfl
    rw [← hcomp]
    exact hx_eq
  have hw : ∀ B : Over S, ((Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩).toFunctor.IsEquivalence := by
    intro B
    let C0 := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩
    let D0 := W0.obj ⟨op B⟩
    let Om : C0 ⟶ D0 := (Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩
    let χB := (χ.app ⟨op B⟩).toFunctor
    haveI hχB : χB.IsEquivalence := hχ B
    haveI : IsDiscrete C0 :=
      Pseudofunctor.isDiscrete_ofPresheaf_obj (P := yoneda.obj C) ⟨op B⟩
    haveI : IsDiscrete (ULiftHom.{1} C0) := isDiscrete_uliftHom (C := C0)
    let compFun : ULiftHom.{1} C0 ⥤ ULiftHom.{1} C0 :=
      (catULift.{1}.map Om).toFunctor ⋙ χB
    have hcompIso : compFun ≅ 𝟭 (ULiftHom.{1} C0) := by
      refine IsDiscrete.natIso (fun a => ?_)
      let b : B ⟶ C := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B) a
      let h := b.op.toLoc
      have hOmObj : (catULift.{1}.map Om).toFunctor.obj a =
          ULiftHom.objUp.{1, 1} ((W0.map h).toFunctor.obj w) := by
        rw [catULift_map_toFunctor]
        change ULiftHom.objUp.{1, 1} (Om.toFunctor.obj (ULiftHom.objDown a)) =
          ULiftHom.objUp.{1, 1} ((W0.map h).toFunctor.obj w)
        congr 1
      have hWmap : ((W0.comp catULift.{1}).map h).toFunctor.obj wlift =
          ULiftHom.objUp.{1, 1} ((W0.map h).toFunctor.obj w) := by
        change (catULift.{1}.map (W0.map h)).toFunctor.obj wlift = _
        rw [catULift_map_toFunctor]
        congr 1
      have hsrc : compFun.obj a =
          χB.obj (((W0.comp catULift.{1}).map h).toFunctor.obj wlift) := by
        change χB.obj ((catULift.{1}.map Om).toFunctor.obj a) = _
        rw [hOmObj, hWmap]
      let eNat : χB.obj (((W0.comp catULift.{1}).map h).toFunctor.obj wlift) ≅
          (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).comp catULift.{1}).map h).toFunctor.obj
            ((χ.app ⟨op C⟩).toFunctor.obj wlift) :=
        (Cat.Hom.toNatIso (χ.naturality h)).app wlift
      have hTarget :
          (((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).comp catULift.{1}).map h).toFunctor.obj
            ((χ.app ⟨op C⟩).toFunctor.obj wlift) = a := by
        rw [hx_eq]
        change (catULift.{1}.map
          ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).map h)).toFunctor.obj
            (ULiftHom.objUp.{1, 1}
              (⟨⟨𝟙 C⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op C⟩)) = a
        rw [catULift_map_toFunctor]
        congr 1
      exact eqToIso hsrc ≪≫ eNat ≪≫ eqToIso hTarget
    haveI hCompEq : compFun.IsEquivalence :=
      Functor.isEquivalence_of_iso hcompIso.symm
    haveI hCompEq' : ((catULift.{1}.map Om).toFunctor ⋙ χB).IsEquivalence := hCompEq
    haveI hFL : (catULift.{1}.map Om).toFunctor.IsEquivalence :=
      Functor.isEquivalence_of_comp_right (catULift.{1}.map Om).toFunctor χB
    exact isEquivalence_of_catULift_map Om (catULift.{1}.map Om) (Iso.refl _) hFL
  refine ⟨w, hw, x, hx1, hx2, hy⟩


theorem isEquivalence_of_slice_universal {iB : F₀ ⟶ (absS S).comp (sliceExtension F₀)}
    {iC : G₀ ⟶ (absS S).comp (sliceExtension G₀)}
    (hB : IsSliceInclusion.{1, 0, 0, 1} F₀ iB) (hC : IsSliceInclusion.{1, 0, 0, 1} G₀ iC)
    (iT : Pseudofunctor.ofPresheaf.{1} (yoneda.obj T) ⟶
      (absS S).comp (schemeStack T.left).toSchPseudofunctor)
    (hT : ∀ (B : Over S) (b : B ⟶ T), (iT.app ⟨op B⟩).toFunctor.obj ⟨⟨b⟩⟩ = ⟨⟨b.left⟩⟩)
    (f : (schemeStack T.left).toSchPseudofunctor ⟶ sliceExtension F₀)
    (g : sliceExtension G₀ ⟶ sliceExtension F₀)
    (ip : iT ≫ (absS S).whiskerLeft f ≅ p₀ ≫ iB)
    (iq : iC ≫ (absS S).whiskerLeft g ≅ q₀ ≫ iB)
    (hf : ∀ (R : Scheme.{0}) (b : R ⟶ T.left),
      SliceExtension.g ((f.app ⟨op R⟩).toFunctor.obj ⟨⟨b⟩⟩) = b ≫ T.hom)
    (hg : ∀ (R : Scheme.{0}) (y : (totalProj G₀).Fiber R),
      SliceExtension.g ((g.app ⟨op R⟩).toFunctor.obj y) = SliceExtension.g y)
    (w : (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀).obj ⟨op C⟩)
    (hw : ∀ B : Over S, ((Pseudofunctor.yonedaPullbackObj.{1}
      (TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀) C w).app ⟨op B⟩).toFunctor.IsEquivalence)
    (P : (schemeStack C.left).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{1, 0} f g)
    (π : C ⟶ T)
    (hfst : ∀ (R : Scheme.{0}) (a : R ⟶ C.left),
      ((P.app ⟨op R⟩).toFunctor.obj ⟨⟨a⟩⟩).fst = ⟨⟨a ≫ π.left⟩⟩)
    (s : ((P.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩).fst ≅
      (iT.app ⟨op C⟩).toFunctor.obj w.fst)
    (t : ((P.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩).snd ≅
      (iC.app ⟨op C⟩).toFunctor.obj w.snd)
    (hst : (f.app ⟨op C.left⟩).toFunctor.map s.hom ≫
        (ip.hom.as.app ⟨op C⟩).toNatTrans.app w.fst ≫
        (iB.app ⟨op C⟩).toFunctor.map w.iso.hom ≫
        (iq.inv.as.app ⟨op C⟩).toNatTrans.app w.snd =
      ((P.app ⟨op C.left⟩).toFunctor.obj ⟨⟨𝟙 C.left⟩⟩).iso.hom ≫
        (g.app ⟨op C.left⟩).toFunctor.map t.hom) (R : Scheme.{0}) :
    (P.app ⟨op R⟩).toFunctor.IsEquivalence := by
  let W0 := TauCeti.Stack.twoFiberProduct.{1, 0} p₀ q₀
  let hc := sliceCone (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq
  obtain ⟨hiB, _⟩ := hB
  obtain ⟨hiC, _⟩ := hC
  have hcFF : ∀ B : Over S,
      (hc.app ⟨op B⟩).toFunctor.Full ∧ (hc.app ⟨op B⟩).toFunctor.Faithful := by
    intro B
    let T_B := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩
    let F0_B := F₀.obj ⟨op B⟩
    let G0_B := G₀.obj ⟨op B⟩
    let X_B := (schemeStack T.left).toSchPseudofunctor.obj ⟨op B.left⟩
    let Y_B := (sliceExtension G₀).obj ⟨op B.left⟩
    let Z_B := (sliceExtension F₀).obj ⟨op B.left⟩
    let p0B : T_B ⥤ F0_B := (p₀.app ⟨op B⟩).toFunctor
    let q0B : G0_B ⥤ F0_B := (q₀.app ⟨op B⟩).toFunctor
    let fB : X_B ⥤ Z_B := (f.app ⟨op B.left⟩).toFunctor
    let gB : Y_B ⥤ Z_B := (g.app ⟨op B.left⟩).toFunctor
    let iX : T_B ⥤ X_B := (iT.app ⟨op B⟩).toFunctor
    let iY : G0_B ⥤ Y_B := (iC.app ⟨op B⟩).toFunctor
    let iZ : F0_B ⥤ Z_B := (iB.app ⟨op B⟩).toFunctor
    let α : iX ⋙ fB ≅ p0B ⋙ iZ :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op B⟩)
    let β : iY ⋙ gB ≅ q0B ⋙ iZ :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq ⟨op B⟩)
    have hα : ∀ x : T_B, (α.app x).hom = (ip.hom.as.app ⟨op B⟩).toNatTrans.app x := by
      intro x
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op B⟩)).hom.app x) = _
      rw [Cat.Hom.toNatIso_hom]
      exact strongIsoApp_hom_toNatTrans_app (e := ip)
        (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := x)
    have hβ : ∀ y : G0_B, (β.app y).inv = (iq.inv.as.app ⟨op B⟩).toNatTrans.app y := by
      intro y
      rw [Iso.app_inv]
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq ⟨op B⟩)).inv.app y) = _
      rw [Cat.Hom.toNatIso_inv]
      exact strongIsoApp_inv_toNatTrans_app (e := iq)
        (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := y)
    haveI hDiscT : IsDiscrete T_B := by
      dsimp only [T_B]
      infer_instance
    haveI hDiscX : IsDiscrete X_B := by
      dsimp only [X_B]
      change IsDiscrete ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T.left)).obj ⟨op B.left⟩)
      infer_instance
    haveI hIYFaith : iY.Faithful := by
      change (iC.app ⟨op B⟩).toFunctor.Faithful
      rw [hiC B]
      exact HodgeAtoms.Stack.inclFibre_faithful (F := G₀) B.left B.hom
    haveI hIZFaith : iZ.Faithful := by
      change (iB.app ⟨op B⟩).toFunctor.Faithful
      rw [hiB B]
      exact HodgeAtoms.Stack.inclFibre_faithful (F := F₀) B.left B.hom
    haveI hTfull : iX.Full := by
      refine Functor.Full.mk (fun {x y} φ => ?_)
      let b : B ⟶ T := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B) x
      let b' : B ⟶ T := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B) y
      have hx : (⟨⟨b⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) = x :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B)).left_inv x
      have hy : (⟨⟨b'⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) = y :=
        (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op B)).left_inv y
      have h1 : iX.obj (⟨⟨b⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) =
          (⟨⟨b.left⟩⟩ : X_B) := hT B b
      have h2 : iX.obj (⟨⟨b'⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) =
          (⟨⟨b'.left⟩⟩ : X_B) := hT B b'
      have hleft_objs : (⟨⟨b.left⟩⟩ : X_B) = ⟨⟨b'.left⟩⟩ := by
        rw [← h1, ← h2, hx, hy]
        exact IsDiscrete.eq_of_hom φ
      have hleft : b.left = b'.left := by
        have hU : (⟨⟨b.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T.left)).obj ⟨op B.left⟩) =
            (⟨⟨b'.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T.left)).obj ⟨op B.left⟩) :=
          hleft_objs
        exact congrArg (fun z : ULift.{1} (Discrete (B.left ⟶ T.left)) => z.down.as) hU
      have hbb : b = b' := Over.OverMorphism.ext hleft
      have hxy : x = y := by
        rw [← hx, ← hy, hbb]
      cases hxy
      refine ⟨𝟙 x, ?_⟩
      rw [iX.map_id]
      exact Subsingleton.elim _ _
    haveI hTfaith : iX.Faithful := by
      refine Functor.Faithful.mk (fun {x y} f g _ => ?_)
      exact Subsingleton.elim f g
    haveI hIYFull : iY.Full := by
      change (iC.app ⟨op B⟩).toFunctor.Full
      rw [hiC B]
      exact HodgeAtoms.Stack.inclFibre_full (F := G₀) B.left B.hom
    haveI hIZFull : iZ.Full := by
      change (iB.app ⟨op B⟩).toFunctor.Full
      rw [hiB B]
      exact HodgeAtoms.Stack.inclFibre_full (F := F₀) B.left B.hom
    haveI hpbFull : (pbMap iX iY iZ α β).Full := pbMap_full iX iY iZ α β
    haveI hpbFaith : (pbMap iX iY iZ α β).Faithful := pbMap_faithful iX iY iZ α β
    have hNat : (hc.app ⟨op B⟩).toFunctor ≅ pbMap iX iY iZ α β := by
      refine NatIso.ofComponents (fun z => ?_) (fun {z z'} h => ?_)
      · refine CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_
        simp only [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
        change ((pbMap iX iY iZ α β).obj z).iso.hom =
          (((sliceCone (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq).app ⟨op B⟩).toFunctor.obj z).iso.hom
        rw [sliceCone_app_obj_iso_hom]
        change (α.app z.fst).hom ≫ iZ.map z.iso.hom ≫ (β.app z.snd).inv =
          (ip.hom.as.app ⟨op B⟩).toNatTrans.app z.fst ≫
            (iB.app ⟨op B⟩).toFunctor.map z.iso.hom ≫
            (iq.inv.as.app ⟨op B⟩).toNatTrans.app z.snd
        rw [hα, hβ]
      · apply CategoricalPullback.hom_ext
        · rw [CategoricalPullback.comp_fst]
          conv_rhs => rw [CategoricalPullback.comp_fst]
          simp only [CategoricalPullback.mkIso_hom_fst, Iso.refl_hom,
            Category.id_comp, Category.comp_id]
          rfl
        · rw [CategoricalPullback.comp_snd]
          conv_rhs => rw [CategoricalPullback.comp_snd]
          simp only [CategoricalPullback.mkIso_hom_snd, Iso.refl_hom,
            Category.id_comp, Category.comp_id]
          rfl
    exact ⟨Functor.Full.of_iso hNat.symm, Functor.Faithful.of_iso hNat.symm⟩
  have hkey : ∀ B : Over S,
      ((repIncl (S := S) C).app ⟨op B⟩).toFunctor ⋙ (P.app ⟨op B.left⟩).toFunctor ≅
      ((Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩).toFunctor ⋙
        (hc.app ⟨op B⟩).toFunctor := by
    intro B
    let C0 := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩
    let J := (repIncl (S := S) C).app ⟨op B⟩ |>.toFunctor
    let PB := (P.app ⟨op B.left⟩).toFunctor
    let Om := (Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩ |>.toFunctor
    let hcB := (hc.app ⟨op B⟩).toFunctor
    refine IsDiscrete.natIso (fun a => ?_)
    let c : B ⟶ C := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B) a
    have ha : a = (⟨⟨c⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B)).left_inv a).symm
    change PB.obj (J.obj a) ≅ hcB.obj (Om.obj a)
    rw [ha]
    change PB.obj (J.obj ⟨⟨c⟩⟩) ≅ hcB.obj (Om.obj ⟨⟨c⟩⟩)
    have hJ : J.obj ⟨⟨c⟩⟩ = (⟨⟨c.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op B.left⟩) :=
      repIncl_app_obj (S := S) C B c
    have hOm : Om.obj ⟨⟨c⟩⟩ = (W0.map c.op.toLoc).toFunctor.obj w := by
      change ((Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩).toFunctor.obj ⟨⟨c⟩⟩ = _
      rw [Pseudofunctor.yonedaPullbackObj_app,
        Pseudofunctor.yonedaPullbackApp_toFunctor_obj]
      rw [show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B)
            (⟨⟨c⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) = c from rfl]
    rw [hJ, hOm]
    let j₀ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op C.left⟩ := ⟨⟨𝟙 C.left⟩⟩
    let hL : (⟨op C.left⟩ : LocallyDiscrete Scheme.{0}ᵒᵖ) ⟶ ⟨op B.left⟩ := c.left.op.toLoc
    have hFj₀ : ((schemeStack C.left).toSchPseudofunctor.map hL).toFunctor.obj j₀ =
        (⟨⟨c.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op B.left⟩) := by
      change ((schemeStack C.left).toSchPseudofunctor.map c.left.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 C.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op C.left⟩) = _
      change ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).map c.left.op.toLoc).toFunctor.obj
        (⟨⟨𝟙 C.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).obj ⟨op C.left⟩) = _
      rw [Pseudofunctor.ofPresheaf_map_obj]
      rfl
    let eP₀ : (P.app ⟨op B.left⟩).toFunctor.obj
        (((schemeStack C.left).toSchPseudofunctor.map hL).toFunctor.obj j₀) ≅
        ((TauCeti.Stack.twoFiberProduct.{1, 0} f g).map hL).toFunctor.obj
          ((P.app ⟨op C.left⟩).toFunctor.obj j₀) :=
      (Cat.Hom.toNatIso (P.naturality hL)).app j₀
    have hst' : (f.app ⟨op C.left⟩).toFunctor.map s.hom ≫
        (((sliceCone (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq).app ⟨op C⟩).toFunctor.obj w).iso.hom =
        ((P.app ⟨op C.left⟩).toFunctor.obj j₀).iso.hom ≫
          (g.app ⟨op C.left⟩).toFunctor.map t.hom := by
      rw [sliceCone_app_obj_iso_hom]
      exact hst
    let e0 : (P.app ⟨op C.left⟩).toFunctor.obj j₀ ≅
        ((sliceCone (S := S) (T := T) (p₀ := p₀) (q₀ := q₀) iT f g ip iq).app ⟨op C⟩).toFunctor.obj w :=
      CategoricalPullback.mkIso s t hst'
    let eG := ((TauCeti.Stack.twoFiberProduct.{1, 0} f g).map hL).toFunctor.mapIso e0
    let h := c.op.toLoc
    let eH := (Cat.Hom.toNatIso (hc.naturality h)).app w
    rw [← hFj₀]
    exact eP₀ ≪≫ eG ≪≫ eH.symm
  have hkey_ff : ∀ B : Over S,
      (((repIncl (S := S) C).app ⟨op B⟩).toFunctor ⋙ (P.app ⟨op B.left⟩).toFunctor).Full ∧
      (((repIncl (S := S) C).app ⟨op B⟩).toFunctor ⋙ (P.app ⟨op B.left⟩).toFunctor).Faithful := by
    intro B
    let Om := (Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩ |>.toFunctor
    let hcB := (hc.app ⟨op B⟩).toFunctor
    have hOmEq : Om.IsEquivalence := hw B
    haveI : Om.Full := hOmEq.full
    haveI : Om.Faithful := hOmEq.faithful
    haveI : hcB.Full := (hcFF B).1
    haveI : hcB.Faithful := (hcFF B).2
    exact ⟨Functor.Full.of_iso (hkey B).symm, Functor.Faithful.of_iso (hkey B).symm⟩
  have hPR_faith : (P.app ⟨op R⟩).toFunctor.Faithful := by
    haveI hDisc : IsDiscrete ((schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩) := by
      change IsDiscrete ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj C.left)).obj ⟨op R⟩)
      infer_instance
    refine Functor.Faithful.mk (fun {x y} f g _ => ?_)
    exact Subsingleton.elim f g
  haveI hDiscT_R : IsDiscrete ((schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩) := by
    change IsDiscrete ((Pseudofunctor.ofPresheaf.{1} (yoneda.obj T.left)).obj ⟨op R⟩)
    infer_instance
  have hPR_full : (P.app ⟨op R⟩).toFunctor.Full := by
    refine Functor.Full.mk (fun {a a'} ψ => ?_)
    change ULift.{1} (Discrete (R ⟶ C.left)) at a a'
    rcases a with ⟨⟨aa⟩⟩
    rcases a' with ⟨⟨aa'⟩⟩
    have hfirst : ((P.app ⟨op R⟩).toFunctor.obj ⟨⟨aa⟩⟩).fst =
        ((P.app ⟨op R⟩).toFunctor.obj ⟨⟨aa'⟩⟩).fst :=
      IsDiscrete.eq_of_hom ψ.fst
    have hpoint : aa ≫ π.left = aa' ≫ π.left := by
      have heq : (⟨⟨aa ≫ π.left⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩) =
          ⟨⟨aa' ≫ π.left⟩⟩ := by
        rw [← hfst R aa, ← hfst R aa']
        exact hfirst
      have hU : (⟨⟨aa ≫ π.left⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T.left)).obj ⟨op R⟩) =
          ⟨⟨aa' ≫ π.left⟩⟩ := heq
      exact congrArg (fun z : ULift.{1} (Discrete (R ⟶ T.left)) => z.down.as) hU
    have hhom : aa ≫ C.hom = aa' ≫ C.hom := by
      rw [← Over.w π]
      simp only [← Category.assoc]
      rw [hpoint]
    let B : Over S := Over.mk (aa ≫ C.hom)
    let c : B ⟶ C := Over.homMk aa rfl
    let c' : B ⟶ C := Over.homMk aa' (by simpa [B] using hhom.symm)
    let J := (repIncl (S := S) C).app ⟨op B⟩ |>.toFunctor
    let PB := (P.app ⟨op B.left⟩).toFunctor
    let JP := J ⋙ PB
    let x0 : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩ := ⟨⟨c⟩⟩
    let x1 : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩ := ⟨⟨c'⟩⟩
    have hJx0 : J.obj x0 = (⟨⟨aa⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩) :=
      repIncl_app_obj (S := S) C B c
    have hJx1 : J.obj x1 = (⟨⟨aa'⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩) :=
      repIncl_app_obj (S := S) C B c'
    have hmapEq : ∀ {X Y : (schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩} (e : X = Y),
        (P.app ⟨op R⟩).toFunctor.map (eqToHom e) =
          eqToHom (congrArg (P.app ⟨op R⟩).toFunctor.obj e) := by
      intro X Y e
      subst e
      simp
    let ψJP : JP.obj x0 ⟶ JP.obj x1 :=
      eqToHom (congrArg (P.app ⟨op R⟩).toFunctor.obj hJx0) ≫ ψ ≫
        eqToHom (congrArg (P.app ⟨op R⟩).toFunctor.obj hJx1).symm
    obtain ⟨φ, hφ⟩ := (hkey_ff B).1.map_surjective ψJP
    refine ⟨eqToHom hJx0.symm ≫ J.map φ ≫ eqToHom hJx1, ?_⟩
    have hJmap : (P.app ⟨op R⟩).toFunctor.map (J.map φ) = ψJP := by
      change (J ⋙ PB).map φ = ψJP at hφ
      simpa [PB, B, J, JP] using hφ
    rw [Functor.map_comp, Functor.map_comp, hmapEq, hmapEq, hJmap]
    dsimp only [ψJP]
    simp only [Category.assoc]
    simp
    erw [Category.id_comp]
  have hPR_ess : (P.app ⟨op R⟩).toFunctor.EssSurj := by
    refine ⟨fun y => ?_⟩
    let fR := (f.app ⟨op R⟩).toFunctor
    let gR := (g.app ⟨op R⟩).toFunctor
    let b : R ⟶ T.left := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T.left) (op R) y.fst
    have hyfst : y.fst = (⟨⟨b⟩⟩ : (schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T.left) (op R)).left_inv y.fst).symm
    let B : Over S := Over.mk (b ≫ T.hom)
    let bbar : B ⟶ T := Over.homMk b rfl
    let s' : (iT.app ⟨op B⟩).toFunctor.obj
        (⟨⟨bbar⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) ≅ y.fst := by
      have hs_eq : (iT.app ⟨op B⟩).toFunctor.obj
          (⟨⟨bbar⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩) = y.fst := by
        rw [hT B bbar]
        exact hyfst.symm
      exact eqToIso hs_eq
    have hg_eq : SliceExtension.g y.snd = b ≫ T.hom := by
      have h1 : SliceExtension.g (fR.obj y.fst) = SliceExtension.g (gR.obj y.snd) :=
        SliceExtension.g_eq_of_hom (F := F₀) y.iso.hom
      have h2 : SliceExtension.g (fR.obj y.fst) = b ≫ T.hom := by
        rw [hyfst]
        exact hf R b
      have h3 : SliceExtension.g (gR.obj y.snd) = SliceExtension.g y.snd := hg R y.snd
      rw [← h3, ← h1, h2]
    let eta : G₀.obj ⟨op (Over.mk (b ≫ T.hom))⟩ :=
      hg_eq ▸ ((SliceExtension.base_eq y.snd).symm ▸ y.snd.1.fiber)
    have ht_eq : (iC.app ⟨op B⟩).toFunctor.obj eta = y.snd := by
      change (iC.app ⟨op B⟩).toFunctor.obj eta = y.snd
      rw [hiC B]
      change SliceExtension.mk (b ≫ T.hom) eta = y.snd
      exact SliceExtension.mk_eta' (F := G₀) y.snd hg_eq
    let t' : (iC.app ⟨op B⟩).toFunctor.obj eta ≅ y.snd := eqToIso ht_eq
    let T_B := (Pseudofunctor.ofPresheaf.{1} (yoneda.obj T)).obj ⟨op B⟩
    let F0_B := F₀.obj ⟨op B⟩
    let G0_B := G₀.obj ⟨op B⟩
    let X_B := (schemeStack T.left).toSchPseudofunctor.obj ⟨op R⟩
    let Y_B := (sliceExtension G₀).obj ⟨op R⟩
    let Z_B := (sliceExtension F₀).obj ⟨op R⟩
    let p0B : T_B ⥤ F0_B := (p₀.app ⟨op B⟩).toFunctor
    let q0B : G0_B ⥤ F0_B := (q₀.app ⟨op B⟩).toFunctor
    let fB : X_B ⥤ Z_B := (f.app ⟨op R⟩).toFunctor
    let gB : Y_B ⥤ Z_B := (g.app ⟨op R⟩).toFunctor
    let iX : T_B ⥤ X_B := (iT.app ⟨op B⟩).toFunctor
    let iY : G0_B ⥤ Y_B := (iC.app ⟨op B⟩).toFunctor
    let iZ : F0_B ⥤ Z_B := (iB.app ⟨op B⟩).toFunctor
    let α : iX ⋙ fB ≅ p0B ⋙ iZ :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op B⟩)
    let β : iY ⋙ gB ≅ q0B ⋙ iZ :=
      Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq ⟨op B⟩)
    haveI hIZFaith : iZ.Faithful := by
      change (iB.app ⟨op B⟩).toFunctor.Faithful
      rw [hiB B]
      exact HodgeAtoms.Stack.inclFibre_faithful (F := F₀) B.left B.hom
    haveI hIZFull : iZ.Full := by
      change (iB.app ⟨op B⟩).toFunctor.Full
      rw [hiB B]
      exact HodgeAtoms.Stack.inclFibre_full (F := F₀) B.left B.hom
    let targetIso : fB.obj (iX.obj ⟨⟨bbar⟩⟩) ≅ gB.obj (iY.obj eta) :=
      fB.mapIso s' ≪≫ y.iso ≪≫ (gB.mapIso t').symm
    let m : p0B.obj ⟨⟨bbar⟩⟩ ≅ q0B.obj eta :=
      iZ.preimageIso ((α.app ⟨⟨bbar⟩⟩).symm ≪≫ targetIso ≪≫ β.app eta)
    let v : W0.obj ⟨op B⟩ := { fst := ⟨⟨bbar⟩⟩, snd := eta, iso := m }
    have hαE : ∀ x : T_B, (α.app x).hom = (ip.hom.as.app ⟨op B⟩).toNatTrans.app x := by
      intro x
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp ip ⟨op B⟩)).hom.app x) = _
      rw [Cat.Hom.toNatIso_hom]
      exact strongIsoApp_hom_toNatTrans_app (e := ip)
        (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := x)
    have hβE : ∀ y : G0_B, (β.app y).inv = (iq.inv.as.app ⟨op B⟩).toNatTrans.app y := by
      intro y
      rw [Iso.app_inv]
      change ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp iq ⟨op B⟩)).inv.app y) = _
      rw [Cat.Hom.toNatIso_inv]
      exact strongIsoApp_inv_toNatTrans_app (e := iq)
        (a := (⟨op B⟩ : LocallyDiscrete (Over S)ᵒᵖ)) (x := y)
    have hIsoV : ((hc.app ⟨op B⟩).toFunctor.obj v).iso.hom = targetIso.hom := by
      rw [show ((hc.app ⟨op B⟩).toFunctor.obj v).iso.hom =
          (ip.hom.as.app ⟨op B⟩).toNatTrans.app v.fst ≫
            (iB.app ⟨op B⟩).toFunctor.map v.iso.hom ≫
            (iq.inv.as.app ⟨op B⟩).toNatTrans.app v.snd from
        sliceCone_app_obj_iso_hom (S := S) (T := T) (p₀ := p₀) (q₀ := q₀)
          iT f g ip iq B v]
      change (ip.hom.as.app ⟨op B⟩).toNatTrans.app v.fst ≫
          iZ.map v.iso.hom ≫
          (iq.inv.as.app ⟨op B⟩).toNatTrans.app v.snd = targetIso.hom
      rw [← hαE v.fst, ← hβE v.snd]
      have hm : iZ.map m.hom = (α.app v.fst).inv ≫ targetIso.hom ≫ (β.app v.snd).hom := by
        change iZ.map (iZ.preimageIso ((α.app v.fst).symm ≪≫ targetIso ≪≫ β.app v.snd)).hom = _
        rw [Functor.preimageIso_hom]
        rw [Functor.map_preimage]
        simp only [Iso.trans_hom, Iso.symm_hom]
      change (α.app v.fst).hom ≫ iZ.map m.hom ≫ (β.app v.snd).inv = targetIso.hom
      rw [hm]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc,
        Iso.hom_inv_id, Category.id_comp]
      rw [Category.comp_id]
    let eVy : (hc.app ⟨op B⟩).toFunctor.obj v ≅ y :=
      CategoricalPullback.mkIso s' t' (by
        rw [hIsoV]
        change fB.map s'.hom ≫ y.iso.hom = targetIso.hom ≫ gB.map t'.hom
        dsimp only [targetIso]
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
        rw [← Functor.mapIso_hom (gB) t']
        simp only [Iso.inv_hom_id, Category.comp_id])
    let OmB := ((Pseudofunctor.yonedaPullbackObj.{1} W0 C w).app ⟨op B⟩).toFunctor
    have hOmEq : OmB.IsEquivalence := hw B
    haveI : OmB.EssSurj := hOmEq.essSurj
    let c0 : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩ := OmB.objPreimage v
    let eOm : OmB.obj c0 ≅ v := OmB.objObjPreimageIso v
    let J := ((repIncl (S := S) C).app ⟨op B⟩).toFunctor
    let hcB := (hc.app ⟨op B⟩).toFunctor
    let eKey : (J ⋙ (P.app ⟨op B.left⟩).toFunctor).obj c0 ≅
        (OmB ⋙ hcB).obj c0 := (hkey B).app c0
    let γ : B ⟶ C := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B) c0
    have hc0 : c0 = (⟨⟨γ⟩⟩ : (Pseudofunctor.ofPresheaf.{1} (yoneda.obj C)).obj ⟨op B⟩) :=
      ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj C) (op B)).left_inv c0).symm
    have hJc0 : J.obj c0 = (⟨⟨γ.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩) := by
      rw [hc0]
      exact repIncl_app_obj (S := S) C B γ
    have hSrc : (J ⋙ (P.app ⟨op B.left⟩).toFunctor).obj c0 =
        (P.app ⟨op R⟩).toFunctor.obj ⟨⟨γ.left⟩⟩ := by
      change (P.app ⟨op B.left⟩).toFunctor.obj (J.obj c0) = _
      rw [hJc0]
      rfl
    refine ⟨(⟨⟨γ.left⟩⟩ : (schemeStack C.left).toSchPseudofunctor.obj ⟨op R⟩),
      ⟨(eqToIso hSrc).symm ≪≫ eKey ≪≫ hcB.mapIso eOm ≪≫ eVy⟩⟩
  exact { faithful := hPR_faith, full := hPR_full, essSurj := hPR_ess }

