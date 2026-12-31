module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientFibre
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.schemeStackSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

namespace ConeQuotientSetup

attribute [local instance] instLocalSmallBridge

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-! ### The zero section `schemeStack X ⟶ S.Z.X` -/

set_option backward.isDefEq.respectTransparency false in
private lemma zeroQuotObjPullIso_id (T : Over X) :
    (S.zeroQuotObjPullIso (𝟙 T)).hom =
      (S.Q.mapId ⟨op T⟩).hom.toNatTrans.app (S.zeroQuotObj T) := by
  have htriv := S.trivialQuotObjPullIso_id T ((Over.mkIdTerminal (X := X)).from T ≫ S.zero)
  dsimp only [zeroQuotObjPullIso, Iso.trans_hom, eqToIso.hom]
  rw [htriv, Category.assoc]
  simp

private def zeroSectionPoint {T : Scheme.{0}} (a : T ⟶ X) :
    S.Z.X.toSchPseudofunctor.obj ⟨op T⟩ :=
  (S.fibFunctor (Over.mk a)).obj (S.zeroQuotObj (Over.mk a))

private def zeroSectionRestriction {T T' : Scheme.{0}} (f : T' ⟶ T) (a : T ⟶ X) :
    S.zeroSectionPoint (f ≫ a) ≅
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj (S.zeroSectionPoint a) :=
  (S.fibFunctor (Over.mk (f ≫ a))).mapIso
      (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ a) ⟶ Over.mk a)).symm ≪≫
    eqToIso (S.pull_obj_fibFunctor f a (S.zeroQuotObj (Over.mk a))).symm

private lemma zeroSectionNat_id_app_aux {T : Scheme.{0}} (g₀ : T ⟶ X) :
    (S.zeroSectionRestriction (𝟙 T) g₀).hom ≫ (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app (S.zeroSectionPoint g₀) =
      eqToHom (congrArg (fun v => S.zeroSectionPoint v) (Category.id_comp g₀)) := by
  dsimp only [zeroSectionRestriction, zeroSectionPoint, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom,
    Over.mk_left, Over.mk_hom]
  let fId : Over.mk (𝟙 T ≫ g₀) ⟶ Over.mk g₀ := Over.homMk (𝟙 T) rfl
  have hidQ : (𝟙 (Over.mk g₀)).op.toLoc = 𝟙 (⟨op (Over.mk g₀)⟩ : LocallyDiscrete (Over X)ᵒᵖ) := rfl
  have htriv' := S.zeroQuotObjPullIso_id (Over.mk g₀)
  have heq : 𝟙 T ≫ g₀ = g₀ := Category.id_comp g₀
  have hobj : (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).obj (S.zeroQuotObj (Over.mk (𝟙 T ≫ g₀))) =
      (S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀)) := by rw [heq]
  have hpull : (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj
        ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))) =
      (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).obj
        ((S.Q.map fId.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) :=
    S.pull_obj_fibFunctor (𝟙 T) g₀ (S.zeroQuotObj (Over.mk g₀))
  have hdom : (S.fibFunctor (Over.mk g₀)).obj
        ((S.Q.map (𝟙 ⟨op (Over.mk g₀)⟩)).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
      (S.Z.X.toSchPseudofunctor.map (𝟙 ⟨op T⟩)).toFunctor.obj
        ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))) := by
    rw [hpull, ← hidQ]
    have hsub : ∀ (g₁ : T ⟶ X) (hg₁ : g₁ = g₀) (f' : Over.mk g₁ ⟶ Over.mk g₀)
        (hf' : f'.left = 𝟙 T),
        (S.fibFunctor (Over.mk g₀)).obj
          ((S.Q.map (𝟙 (Over.mk g₀)).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
        (S.fibFunctor (Over.mk g₁)).obj
          ((S.Q.map f'.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) := by
      intro g₁ hg₁ f' hf'; subst hg₁
      have hfEq : f' = 𝟙 (Over.mk g₁) := by ext1; exact hf'
      subst hfEq; rfl
    exact hsub (𝟙 T ≫ g₀) heq fId rfl
  have hmapId := S.mapId_fibFunctor g₀ (S.zeroQuotObj (Over.mk g₀)) hdom
  have hiso : eqToHom hpull ≫
      (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).hom ≫
      eqToHom hobj =
    (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
      ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))) := by
    apply (Iso.cancel_iso_hom_left (eqToIso hdom) _ _).mp
    dsimp only [eqToIso.hom]
    rw [hmapId, ← htriv']
    simp only [eqToHom_trans_assoc]
    have hsub : ∀ (g₁ : T ⟶ X) (hg₁ : g₁ = g₀) (f' : Over.mk g₁ ⟶ Over.mk g₀)
        (hf' : f'.left = 𝟙 T)
        (h1 : (S.fibFunctor (Over.mk g₀)).obj ((S.Q.map (𝟙 (Over.mk g₀)).op.toLoc).toFunctor.obj
            (S.zeroQuotObj (Over.mk g₀))) =
          (S.fibFunctor (Over.mk g₁)).obj ((S.Q.map f'.op.toLoc).toFunctor.obj
            (S.zeroQuotObj (Over.mk g₀))))
        (h2 : (S.fibFunctor (Over.mk g₁)).obj (S.zeroQuotObj (Over.mk g₁)) =
          (S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))),
        eqToHom h1 ≫
          (S.fibFunctor (Over.mk g₁)).map (S.zeroQuotObjPullIso f').hom ≫
          eqToHom h2 =
        (S.fibFunctor (Over.mk g₀)).map (S.zeroQuotObjPullIso (𝟙 (Over.mk g₀))).hom := by
      intro g₁ hg₁ f' hf' h1 h2
      subst hg₁
      have hfEq : f' = 𝟙 (Over.mk g₁) := by ext1; exact hf'
      subst hfEq
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact hsub (𝟙 T ≫ g₀) heq fId rfl (hdom.trans hpull) hobj
  calc ((S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).inv ≫
          eqToHom hpull.symm) ≫
        (S.Z.X.toSchPseudofunctor.mapId ⟨op T⟩).hom.toNatTrans.app
          ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀)))
      = ((S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).inv ≫
          eqToHom hpull.symm) ≫
        (eqToHom hpull ≫
          (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).hom ≫
          eqToHom hobj) := congrArg _ hiso.symm
    _ = (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).inv ≫
        (eqToHom hpull.symm ≫ eqToHom hpull) ≫
        (S.fibFunctor (Over.mk (𝟙 T ≫ g₀))).map (S.zeroQuotObjPullIso fId).hom ≫
        eqToHom hobj := by simp only [Category.assoc]
    _ = eqToHom hobj := by
        rw [eqToHom_trans, eqToHom_refl, Category.id_comp (_ ≫ eqToHom hobj),
          ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.id_comp (eqToHom hobj)]

set_option backward.isDefEq.respectTransparency false in
private lemma zeroQuotObjPullIso_comp {T₀ T₁ T₂ : Over X} (f1 : T₁ ⟶ T₀) (f2 : T₂ ⟶ T₁) :
    (S.zeroQuotObjPullIso (f2 ≫ f1)).hom =
      (S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app (S.zeroQuotObj T₀) ≫
      (S.Q.map f2.op.toLoc).toFunctor.map (S.zeroQuotObjPullIso f1).hom ≫
      (S.zeroQuotObjPullIso f2).hom := by
  have htriv := S.trivialQuotObjPullIso_comp f1 f2
    ((Over.mkIdTerminal (X := X)).from T₀ ≫ S.zero)
  dsimp only [zeroQuotObjPullIso, Iso.trans_hom, eqToIso.hom]
  rw [htriv]
  simp only [Category.assoc, CategoryTheory.Functor.map_comp]
  congr 1
  congr 1
  have hq : f1 ≫ (Over.mkIdTerminal (X := X)).from T₀ ≫ S.zero =
      (Over.mkIdTerminal (X := X)).from T₁ ≫ S.zero := by
    rw [← Category.assoc]; congr 1; exact (Over.mkIdTerminal (X := X)).hom_ext _ _
  rw [eqToHom_trans]
  have htriv_congr : ∀ {c₁ c₂ : T₁ ⟶ S.H} (hc : c₁ = c₂)
      {y : S.Q.obj ⟨op T₂⟩}
      (q1 : S.trivialQuotObj T₁ c₁ = S.trivialQuotObj T₁ c₂)
      (q2 : S.trivialQuotObj T₂ (f2 ≫ c₁) = y)
      (q3 : S.trivialQuotObj T₂ (f2 ≫ c₂) = y),
      (S.trivialQuotObjPullIso f2 c₁).hom ≫ eqToHom q2 =
        (S.Q.map f2.op.toLoc).toFunctor.map (eqToHom q1) ≫
          (S.trivialQuotObjPullIso f2 c₂).hom ≫ eqToHom q3 := by
    rintro c₁ _ rfl _ q1 q2 q3
    simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  exact htriv_congr hq _ _ _

set_option backward.isDefEq.respectTransparency false in
private lemma zeroQuotObjPullIso_comp_inv_fib {T₀ T₁ T₂ : Scheme.{0}}
    (f₀ : T₁ ⟶ T₀) (g₁ : T₂ ⟶ T₁) (g₀ : T₀ ⟶ X) :
    let f1 : Over.mk (f₀ ≫ g₀) ⟶ Over.mk g₀ := Over.homMk f₀ rfl
    let f2 : Over.mk (g₁ ≫ f₀ ≫ g₀) ⟶ Over.mk (f₀ ≫ g₀) := Over.homMk g₁ rfl
    let hq : (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
          ((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
        (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
          ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) := rfl
    (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map (S.zeroQuotObjPullIso (f2 ≫ f1)).inv ≫
      eqToHom hq ≫
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map
        ((S.Q.mapComp f1.op.toLoc f2.op.toLoc).hom.toNatTrans.app (S.zeroQuotObj (Over.mk g₀))) =
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map (S.zeroQuotObjPullIso f2).inv ≫
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map
        ((S.Q.map f2.op.toLoc).toFunctor.map (S.zeroQuotObjPullIso f1).inv) := by
  intro f1 f2 hq
  rw [eqToHom_refl, Category.id_comp, ← CategoryTheory.Functor.map_comp,
    ← CategoryTheory.Functor.map_comp]
  congr 1
  rw [Iso.inv_comp_eq, S.zeroQuotObjPullIso_comp f1 f2]
  simp [← CategoryTheory.Functor.map_comp]

private lemma zeroQuotObjPullIso_transport {T U : Scheme.{0}} (k : T ⟶ X)
    {b c : U ⟶ X} (he : b = c) (m : Over.mk b ⟶ Over.mk k) (n : Over.mk c ⟶ Over.mk k)
    (hm : m.left = n.left)
    (h1 : (S.fibFunctor (Over.mk b)).obj (S.zeroQuotObj (Over.mk b)) =
          (S.fibFunctor (Over.mk c)).obj (S.zeroQuotObj (Over.mk c)))
    {A D : S.Z.X.toSchPseudofunctor.obj ⟨op U⟩}
    (h2 : A = (S.fibFunctor (Over.mk b)).obj
      ((S.Q.map m.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk k))))
    (h3 : (S.fibFunctor (Over.mk c)).obj
      ((S.Q.map n.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk k))) = D)
    (h4 : D = A) :
    (S.fibFunctor (Over.mk b)).map (S.zeroQuotObjPullIso m).inv ≫ eqToHom h2.symm =
      eqToHom h1 ≫ (S.fibFunctor (Over.mk c)).map (S.zeroQuotObjPullIso n).inv ≫
      eqToHom h3 ≫ eqToHom h4 := by
  subst c
  have e : m = n := Over.OverMorphism.ext hm
  subst n
  subst A
  subst D
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma zeroSectionNat_comp_app_aux {T₀ T₁ T₂ : Scheme.{0}}
    (f₀ : T₁ ⟶ T₀) (g₁ : T₂ ⟶ T₁)
    (g₀ : T₀ ⟶ X) :
    (S.zeroSectionRestriction (g₁ ≫ f₀) g₀).hom ≫ (S.Z.X.toSchPseudofunctor.mapComp f₀.op.toLoc g₁.op.toLoc).hom.toNatTrans.app (S.zeroSectionPoint g₀) =
      eqToHom (congrArg (fun v => S.zeroSectionPoint v) (Category.assoc g₁ f₀ g₀)) ≫
        (S.zeroSectionRestriction g₁ (f₀ ≫ g₀)).hom ≫ (S.Z.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.map (S.zeroSectionRestriction f₀ g₀).hom := by
  dsimp only [zeroSectionRestriction, zeroSectionPoint, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, eqToIso.hom]
  let f1 : Over.mk (f₀ ≫ g₀) ⟶ Over.mk g₀ := Over.homMk f₀ rfl
  let f2 : Over.mk (g₁ ≫ f₀ ≫ g₀) ⟶ Over.mk (f₀ ≫ g₀) := Over.homMk g₁ rfl
  let f12 : Over.mk ((g₁ ≫ f₀) ≫ g₀) ⟶ Over.mk g₀ := Over.homMk (g₁ ≫ f₀) rfl
  have h3 := S.zeroQuotObjPullIso_comp_inv_fib f₀ g₁ g₀
  have hassoc : (g₁ ≫ f₀) ≫ g₀ = g₁ ≫ f₀ ≫ g₀ := Category.assoc _ _ _
  have hobj : (S.fibFunctor (Over.mk ((g₁ ≫ f₀) ≫ g₀))).obj
        (S.zeroQuotObj (Over.mk ((g₁ ≫ f₀) ≫ g₀))) =
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
        (S.zeroQuotObj (Over.mk (g₁ ≫ f₀ ≫ g₀))) := by
    rw [hassoc]
  have hpullFG : (S.Z.X.toSchPseudofunctor.map (f₀.op.toLoc ≫ g₁.op.toLoc)).toFunctor.obj
        ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))) =
      (S.fibFunctor (Over.mk ((g₁ ≫ f₀) ≫ g₀))).obj
        ((S.Q.map f12.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) :=
    S.pull_obj_fibFunctor (g₁ ≫ f₀) g₀ (S.zeroQuotObj (Over.mk g₀))
  have hqcomp : (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
        ((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
        ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) := rfl
  have hdom : (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
        ((S.Q.map (f1.op.toLoc ≫ f2.op.toLoc)).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
      (S.Z.X.toSchPseudofunctor.map (f₀.op.toLoc ≫ g₁.op.toLoc)).toFunctor.obj
        ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀))) := by
    rw [← hqcomp, hpullFG]
    have hsub : ∀ (g₂ : T₂ ⟶ X) (hg₂ : g₂ = g₁ ≫ f₀ ≫ g₀)
        (f' : Over.mk g₂ ⟶ Over.mk g₀) (hf' : f'.left = g₁ ≫ f₀),
        (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
          ((S.Q.map (f2 ≫ f1).op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) =
        (S.fibFunctor (Over.mk g₂)).obj
          ((S.Q.map f'.op.toLoc).toFunctor.obj (S.zeroQuotObj (Over.mk g₀))) := by
      intro g₂ hg₂ f' hf'; subst hg₂
      have hfEq : f' = f2 ≫ f1 := by ext1; exact hf'
      subst hfEq; rfl
    exact hsub ((g₁ ≫ f₀) ≫ g₀) hassoc f12 rfl
  have hcod : (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).obj
        ((S.Q.map f2.op.toLoc).toFunctor.obj ((S.Q.map f1.op.toLoc).toFunctor.obj
          (S.zeroQuotObj (Over.mk g₀)))) =
      (S.Z.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.obj
        ((S.Z.X.toSchPseudofunctor.map f₀.op.toLoc).toFunctor.obj
          ((S.fibFunctor (Over.mk g₀)).obj (S.zeroQuotObj (Over.mk g₀)))) := by
    rw [S.pull_obj_fibFunctor f₀ g₀, S.pull_obj_fibFunctor g₁ (f₀ ≫ g₀)]
  have h4 : (S.fibFunctor (Over.mk ((g₁ ≫ f₀) ≫ g₀))).map (S.zeroQuotObjPullIso f12).inv ≫
        eqToHom hpullFG.symm =
      eqToHom hobj ≫
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map (S.zeroQuotObjPullIso (f2 ≫ f1)).inv ≫
      eqToHom hqcomp ≫ eqToHom hdom :=
    S.zeroQuotObjPullIso_transport g₀ hassoc f12 (f2 ≫ f1) rfl hobj hpullFG hqcomp hdom
  have hRHS_eq : (S.Z.X.toSchPseudofunctor.map g₁.op.toLoc).toFunctor.map
        ((S.fibFunctor (Over.mk (f₀ ≫ g₀))).map (S.zeroQuotObjPullIso f1).inv ≫
          eqToHom (S.pull_obj_fibFunctor f₀ g₀ (S.zeroQuotObj (Over.mk g₀))).symm) =
      eqToHom (S.pull_obj_fibFunctor g₁ (f₀ ≫ g₀) (S.zeroQuotObj (Over.mk (f₀ ≫ g₀)))) ≫
      (S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map
        ((S.Q.map f2.op.toLoc).toFunctor.map (S.zeroQuotObjPullIso f1).inv) ≫
      eqToHom hcod := by
    rw [CategoryTheory.Functor.map_comp, S.pull_map_fibFunctor g₁ (f₀ ≫ g₀),
      CategoryTheory.eqToHom_map, Category.assoc, Category.assoc, eqToHom_trans]
  dsimp only [Over.mk_left, Over.mk_hom, CategoryTheory.op_comp, Quiver.Hom.comp_toLoc]
  rw [h4, hRHS_eq]
  simp only [Category.assoc]
  have hmapComp := S.mapComp_fibFunctor f₀ g₁ g₀ (S.zeroQuotObj (Over.mk g₀)) hdom hcod
  rw [hmapComp]
  rw [← Category.assoc (eqToHom hqcomp),
    ← Category.assoc ((S.fibFunctor (Over.mk (g₁ ≫ f₀ ≫ g₀))).map (S.zeroQuotObjPullIso (f2 ≫ f1)).inv),
    h3]
  simp only [Category.assoc]
  rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp (_ ≫ eqToHom hcod)]

/-- The zero section `schemeStack X ⟶ S.Z.X`. -/
def zeroSectionTrans :
    (schemeStack X).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor := by
  exact sectionOfRestrictionIsos S.Z.X.toSchPseudofunctor S.zeroSectionPoint S.zeroSectionRestriction
    (fun a => S.zeroSectionNat_id_app_aux a)
    (fun f g a => S.zeroSectionNat_comp_app_aux f g a)

lemma zeroSectionTrans_obj {T : Scheme.{0}} (g : T ⟶ X) :
    (S.zeroSectionTrans.app ⟨op T⟩).toFunctor.obj
        (show (schemeStack X).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨g⟩⟩) =
      (S.fibFunctor (Over.mk g)).obj (S.zeroQuotObj (Over.mk g)) := by
  unfold zeroSectionTrans
  exact sectionOfRestrictionIsos_obj S.Z.X.toSchPseudofunctor S.zeroSectionPoint
    S.zeroSectionRestriction _ _ g

/-- `zeroSectionTrans` is a section of `S.Z.toBase`. -/
def zeroSectionTrans_over :
    S.zeroSectionTrans ≫ S.Z.toBase ≅ 𝟙 (schemeStack X).toSchPseudofunctor :=
  schemeStackStrongTransIso (fun V x => by
    rcases V with ⟨⟨T⟩⟩
    rcases x with ⟨⟨a⟩⟩
    exact (congrArg (fun p => schemeStackObj ((S.Z.toBase.app ⟨op T⟩).toFunctor.obj p))
      (S.zeroSectionTrans_obj a)).trans
      (congrArg (fun p => schemeStackObj p)
        (S.toBase_fibFunctor_obj a (S.zeroQuotObj (Over.mk a)))))

set_option backward.isDefEq.respectTransparency false in
lemma toBase_comp_zeroSection_naturality_mk {T T' : Scheme.{0}} (f : T' ⟶ T)
    (g : T ⟶ X) (x : S.Q.obj ⟨op (Over.mk g)⟩)
    (hdom : (S.fibFunctor (Over.mk (f ≫ g))).obj (S.zeroQuotObj (Over.mk (f ≫ g))) =
      ((S.Z.toBase.app ⟨op T'⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T'⟩).toFunctor).obj
        ((S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((S.fibFunctor (Over.mk g)).obj x)))
    (hcod : (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((S.fibFunctor (Over.mk g)).obj (S.zeroQuotObj (Over.mk g))) =
      (S.Z.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (((S.Z.toBase.app ⟨op T⟩).toFunctor ⋙ (S.zeroSectionTrans.app ⟨op T⟩).toFunctor).obj
          ((S.fibFunctor (Over.mk g)).obj x))) :
    eqToHom hdom ≫
      ((S.Z.toBase ≫ S.zeroSectionTrans).naturality f.op.toLoc).hom.toNatTrans.app
        ((S.fibFunctor (Over.mk g)).obj x) =
      (S.fibFunctor (Over.mk (f ≫ g))).map
        (S.zeroQuotObjPullIso (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g)).inv ≫
      eqToHom (S.pull_obj_fibFunctor f g (S.zeroQuotObj (Over.mk g))).symm ≫
      eqToHom hcod := by
  let a := (S.fibFunctor (Over.mk g)).obj x
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  have hsub : (S.Z.toBase.naturality f.op.toLoc).hom.toNatTrans.app a = 𝟙 _ :=
    schemeStack_hom_subsingleton ⟨op T'⟩ _ _ _ _
  rw [hsub, CategoryTheory.Functor.map_id, Category.id_comp]
  have hy : (S.Z.toBase.app ⟨op T⟩).toFunctor.obj a = ⟨⟨g⟩⟩ := S.toBase_fibFunctor_obj g x
  unfold zeroSectionTrans at hdom hcod ⊢
  exact sectionOfRestrictionIsos_naturality_app S.Z.X.toSchPseudofunctor S.zeroSectionPoint
    S.zeroSectionRestriction _ _ f g _ hy _ _ (by unfold zeroSectionRestriction; rfl) hdom hcod

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
