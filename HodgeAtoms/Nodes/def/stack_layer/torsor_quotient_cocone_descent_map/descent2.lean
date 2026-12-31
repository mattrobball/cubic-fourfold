module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.torsor_quotient_cocone_descent_map.helpers
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.torsor_label_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_comp_label
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.Over
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.TorsorCoconeDescent

universe u v₁ v₂

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HodgeAtoms.Stack.TorsorCoconeDescent.coconeTargetGroupoid

section DescentHelpers

variable {S : Scheme.{u}} {G H : Grp (Over S)}
  [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (ρ : H ⟶ G) (X Z : FppfSliceStack S)
  (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (c : A.action ⟶ (trivialCoherentAction (yonedaGrp.obj G) Z.val).action)
omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
/-- The image under `coconeForgetLabels` of the component at the identity label of the fibre of
`coconePost (m₁ ≫ m₂)` is the composite of the images of the components for `m₁` and `m₂`,
followed by the transport along the equality of transported labels. -/
private lemma coconeDescentMap_comp_forget
    {t₁ t₂ t₃ : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m₁ : t₁ ⟶ t₂) (m₂ : t₂ ⟶ t₃)
    (hl_eq : (schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m₂).base)).obj ((schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m₁).base)).obj (coconeLbl ρ X Z A c t₁ (𝟙 (coconeTorsor ρ X Z A c t₁).E))) =
      (schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map (m₁ ≫ m₂)).base)).obj (coconeLbl ρ X Z A c t₁ (𝟙 (coconeTorsor ρ X Z A c t₁).E))) :
    (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map (m₁ ≫ m₂)).fiber).app (coconeLbl ρ X Z A c t₁ (𝟙 (coconeTorsor ρ X Z A c t₁).E))) =
      (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map m₁).fiber).app (coconeLbl ρ X Z A c t₁ (𝟙 (coconeTorsor ρ X Z A c t₁).E))) ≫
      (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map m₂).fiber).app ((schemeActionLabelsMap H ((torsorTotalSpace H).map ((coconePost ρ X Z A c).map m₁).base)).obj (coconeLbl ρ X Z A c t₁ (𝟙 (coconeTorsor ρ X Z A c t₁).E)))) ≫
      eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq) := by
  exact stackActionQuotientTotal_map_comp_label (coconePost ρ X Z A c) (coconeForgetLabels ρ Z)
    m₁ m₂ _ hl_eq

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentMap_comp
    {t₁ t₂ t₃ : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    (m₁ : t₁ ⟶ t₂) (m₂ : t₂ ⟶ t₃) :
    coconeDescentMap ρ X Z A c (m₁ ≫ m₂) =
      coconeDescentMap ρ X Z A c m₁ ≫
        (Z.val.map m₁.base.op.toLoc).toFunctor.map (coconeDescentMap ρ X Z A c m₂) ≫
        (Z.val.mapComp m₂.base.op.toLoc m₁.base.op.toLoc).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c t₃) := by
  symm
  apply (coconeDescentMap_iff ρ X Z A c (m₁ ≫ m₂) _).mpr
  let d₁ := coconeDescentMap ρ X Z A c m₁
  let d₂ := coconeDescentMap ρ X Z A c m₂
  let d₁₂ := d₁ ≫ (Z.val.map m₁.base.op.toLoc).toFunctor.map d₂ ≫
    (Z.val.mapComp m₂.base.op.toLoc m₁.base.op.toLoc).inv.toNatTrans.app
      (coconeDescentObj ρ X Z A c t₃)
  have hcompG :
      (⟨(m₁ ≫ m₂).base.op, inv d₁₂⟩ :
        (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
        ⟨op t₁.base, coconeDescentObj ρ X Z A c t₁⟩) =
      ((⟨m₂.base.op, inv d₂⟩ :
        (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
        ⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩) ≫
      (⟨m₁.base.op, inv d₁⟩ :
        (⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩ : Z.val.Grothendieck) ⟶
        ⟨op t₁.base, coconeDescentObj ρ X Z A c t₁⟩) :
        (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
        ⟨op t₁.base, coconeDescentObj ρ X Z A c t₁⟩) := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ rfl ?_
    simp only [eqToHom_refl, Category.id_comp, Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
    dsimp only [d₁₂]
    rw [IsIso.inv_comp, IsIso.inv_comp, Functor.map_inv, Category.assoc]
    congr 1
    exact IsIso.inv_eq_of_hom_inv_id
      (Cat.Hom.inv_hom_id_toNatTrans_app (Z.val.mapComp m₂.base.op.toLoc m₁.base.op.toLoc) _)
  rw [hcompG, Category.assoc]
  let q₁ := coconeTorsor ρ X Z A c t₁
  let m₀ := coconeLbl ρ X Z A c t₁ (𝟙 q₁.E)
  let f₁ := ((coconePost ρ X Z A c).map m₁).base
  let f₂ := ((coconePost ρ X Z A c).map m₂).base
  let f₁₂ := ((coconePost ρ X Z A c).map (m₁ ≫ m₂)).base
  let lMap₁ := schemeActionLabelsMap H ((torsorTotalSpace H).map f₁)
  let lMap₂ := schemeActionLabelsMap H ((torsorTotalSpace H).map f₂)
  let lMap₁₂ := schemeActionLabelsMap H ((torsorTotalSpace H).map f₁₂)
  have hpost_comp : (coconePost ρ X Z A c).map (m₁ ≫ m₂) =
      (coconePost ρ X Z A c).map m₁ ≫ (coconePost ρ X Z A c).map m₂ :=
    (coconePost ρ X Z A c).map_comp m₁ m₂
  have hf_eq : f₁₂ = f₁ ≫ f₂ := congrArg Pseudofunctor.CoGrothendieck.Hom.base hpost_comp
  have htor_comp : (torsorTotalSpace H).map f₁₂ =
      (torsorTotalSpace H).map f₁ ≫ (torsorTotalSpace H).map f₂ := by
    rw [hf_eq]
    exact (torsorTotalSpace H).map_comp f₁ f₂
  have hl_eq : lMap₂.obj (lMap₁.obj m₀) = lMap₁₂.obj m₀ := by
    dsimp only [lMap₁, lMap₂, lMap₁₂]
    rw [htor_comp]
    change (⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op q₁.E),
        ⟨⟨(𝟙 q₁.E ≫ ((torsorTotalSpace H).map f₁).hom) ≫ ((torsorTotalSpace H).map f₂).hom⟩⟩⟩ :
        SchemeActionLabels H ((torsorTotalSpace H).obj ((coconePost ρ X Z A c).obj t₃).base)) =
      ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op q₁.E),
        ⟨⟨𝟙 q₁.E ≫ ((torsorTotalSpace H).map f₁).hom ≫ ((torsorTotalSpace H).map f₂).hom⟩⟩⟩
    rw [Category.assoc]
  have hv_comp : (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map (m₁ ≫ m₂)).fiber).app m₀) =
      (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map m₁).fiber).app m₀) ≫
      (coconeForgetLabels ρ Z).map
        ((CategoryTheory.Functor.Fiber.fiberInclusion.map
          ((coconePost ρ X Z A c).map m₂).fiber).app (lMap₁.obj m₀)) ≫
      eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq) :=
    coconeDescentMap_comp_forget ρ X Z A c m₁ m₂ hl_eq
  rw [hv_comp]
  calc
    (⟨m₂.base.op, inv d₂⟩ :
          (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
          ⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩) ≫
        (⟨m₁.base.op, inv d₁⟩ :
          (⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩ : Z.val.Grothendieck) ⟶
          ⟨op t₁.base, coconeDescentObj ρ X Z A c t₁⟩) ≫
        coconeDescentChi ρ X Z A c t₁ m₀ ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m₁).fiber).app m₀) ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m₂).fiber).app (lMap₁.obj m₀)) ≫
        eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq)
      = (⟨m₂.base.op, inv d₂⟩ :
          (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
          ⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩) ≫
        ((⟨m₁.base.op, inv d₁⟩ :
            (⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩ : Z.val.Grothendieck) ⟶
            ⟨op t₁.base, coconeDescentObj ρ X Z A c t₁⟩) ≫
          coconeDescentChi ρ X Z A c t₁ m₀ ≫
          (coconeForgetLabels ρ Z).map
            ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m₁).fiber).app m₀)) ≫
        (coconeForgetLabels ρ Z).map
          ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m₂).fiber).app (lMap₁.obj m₀)) ≫
        eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq) := by
          simp only [Category.assoc]
    _ = ((⟨m₂.base.op, inv d₂⟩ :
            (⟨op t₃.base, coconeDescentObj ρ X Z A c t₃⟩ : Z.val.Grothendieck) ⟶
            ⟨op t₂.base, coconeDescentObj ρ X Z A c t₂⟩) ≫
          coconeDescentChi ρ X Z A c t₂ (lMap₁.obj m₀) ≫
          (coconeForgetLabels ρ Z).map
            ((CategoryTheory.Functor.Fiber.fiberInclusion.map ((coconePost ρ X Z A c).map m₂).fiber).app (lMap₁.obj m₀))) ≫
        eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq) := by
          rw [coconeDescentMap_spec ρ X Z A c m₁ m₀]; simp only [Category.assoc]; rfl
    _ = coconeDescentChi ρ X Z A c t₃ (lMap₂.obj (lMap₁.obj m₀)) ≫
        eqToHom (congrArg (coconeEval ρ X Z A c t₃).obj hl_eq) := by
          rw [coconeDescentMap_spec ρ X Z A c m₂ (lMap₁.obj m₀)]
    _ = coconeDescentChi ρ X Z A c t₃ (lMap₁₂.obj m₀) :=
          coconeDescentChi_congr ρ X Z A c t₃ hl_eq

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeDescentMap_congr
    {t t' : (stackActionQuotientSlicePresentation H X
      (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck}
    {m₁ m₂ : t ⟶ t'} (h : m₁ = m₂) :
    coconeDescentMap ρ X Z A c m₁ =
      coconeDescentMap ρ X Z A c m₂ ≫
        eqToHom (congrArg (fun k => (Z.val.map k.base.op.toLoc).toFunctor.obj
          (coconeDescentObj ρ X Z A c t')) h.symm) := by
  subst h
  simp

abbrev coconeMVert
    {U : LocallyDiscrete (Over S)ᵒᵖ}
    {x y : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1.obj U}
    (φ : x ⟶ y) :
    (⟨U.as.unop, x⟩ : (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) ⟶
      ⟨U.as.unop, y⟩ :=
  ⟨𝟙 U.as.unop, φ ≫ ((stackActionQuotientSlicePresentation H X
    (A.restrictGroup (yonedaGrp.map ρ))).1.mapId U).inv.toNatTrans.app y⟩

abbrev coconeMCart
    {U V : LocallyDiscrete (Over S)ᵒᵖ} (f : U ⟶ V)
    (x : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1.obj U) :
    (⟨V.as.unop, ((stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.map f).toFunctor.obj x⟩ :
      (stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.CoGrothendieck) ⟶
      ⟨U.as.unop, x⟩ :=
  ⟨f.as.unop, 𝟙 (((stackActionQuotientSlicePresentation H X
    (A.restrictGroup (yonedaGrp.map ρ))).1.map f).toFunctor.obj x)⟩

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeMVert_def {U : LocallyDiscrete (Over S)ᵒᵖ}
    {x y : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1.obj U}
    (φ : x ⟶ y) :
    coconeMVert ρ X A φ =
      ⟨𝟙 U.as.unop, φ ≫ ((stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.mapId U).inv.toNatTrans.app y⟩ := by rfl

omit [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] in
lemma coconeMCart_def {U V : LocallyDiscrete (Over S)ᵒᵖ} (f : U ⟶ V)
    (x : (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1.obj U) :
    coconeMCart ρ X A f x =
      ⟨f.as.unop, 𝟙 (((stackActionQuotientSlicePresentation H X
        (A.restrictGroup (yonedaGrp.map ρ))).1.map f).toFunctor.obj x)⟩ := by rfl

abbrev coconeAppF (U : LocallyDiscrete (Over S)ᵒᵖ) :
    (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1.obj U ⥤
      Z.val.obj U where
  obj x := coconeDescentObj ρ X Z A c ⟨U.as.unop, x⟩
  map {x y} φ :=
    coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ) ≫
      (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩)
  map_id x := by
    let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
    have hm : coconeMVert ρ X A (𝟙 x) = 𝟙 (⟨U.as.unop, x⟩ : P.CoGrothendieck) := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
      simp [coconeMVert]
    have hdm : coconeDescentMap ρ X Z A c (coconeMVert ρ X A (𝟙 x)) =
        coconeDescentMap ρ X Z A c (𝟙 (⟨U.as.unop, x⟩ : P.CoGrothendieck)) := by
      simpa using coconeDescentMap_congr ρ X Z A c hm
    rw [hdm, coconeDescentMap_id, Cat.Hom.inv_hom_id_toNatTrans_app]
    rfl
  map_comp {x y z} φ ψ := by
    let P := (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).1
    have hm : coconeMVert ρ X A (φ ≫ ψ) = coconeMVert ρ X A φ ≫ coconeMVert ρ X A ψ := by
      refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ (by simp [coconeMVert]) ?_
      rw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber]
      dsimp only [coconeMVert]
      rw [eqToHom_refl, Category.comp_id, Category.assoc, Category.assoc]
      refine congrArg (φ ≫ ·) ?_
      have hnat := ((P.mapId U).inv.toNatTrans.naturality ψ).symm
      simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hnat
      have hmc : (P.mapComp (𝟙 U) (𝟙 U)).inv.toNatTrans.app z =
          (P.map (𝟙 U)).toFunctor.map ((P.mapId U).hom.toNatTrans.app z) := by
        have := P.mapComp_id_left_inv_app (𝟙 U) z
        simpa [coconeMapTwo_app_eq_eqToHom] using this
      have hinv_hom : (P.mapId U).inv.toNatTrans.app z ≫ (P.mapId U).hom.toNatTrans.app z = 𝟙 z :=
        Cat.Hom.inv_hom_id_toNatTrans_app (P.mapId U) z
      change ψ ≫ (P.mapId U).inv.toNatTrans.app z =
        (P.mapId U).inv.toNatTrans.app y ≫
          (P.map (𝟙 U)).toFunctor.map (ψ ≫ (P.mapId U).inv.toNatTrans.app z) ≫
          (P.mapComp (𝟙 U) (𝟙 U)).inv.toNatTrans.app z
      rw [hmc, CategoryTheory.Functor.map_comp, Category.assoc, ← CategoryTheory.Functor.map_comp,
        hinv_hom, CategoryTheory.Functor.map_id,
        Category.comp_id ((P.map (𝟙 U)).toFunctor.map ψ), hnat]
    have hdm := coconeDescentMap_congr ρ X Z A c hm
    rw [hdm, coconeDescentMap_comp]
    simp only [Category.assoc]
    refine congrArg (coconeDescentMap ρ X Z A c (coconeMVert ρ X A φ) ≫ ·) ?_
    have hmc : (Z.val.mapComp (𝟙 U) (𝟙 U)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩) ≫
        eqToHom (by simp) =
        (Z.val.map (𝟙 U)).toFunctor.map ((Z.val.mapId U).hom.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩)) := by
      have := Z.val.mapComp_id_left_inv_app (𝟙 U) (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩)
      simpa [coconeMapTwo_app_eq_eqToHom] using this
    change (Z.val.map (𝟙 U)).toFunctor.map (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ψ)) ≫
        (Z.val.mapComp (𝟙 U) (𝟙 U)).inv.toNatTrans.app
          (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩) ≫
        eqToHom (by simp) ≫
        (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩) =
      (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩) ≫
        coconeDescentMap ρ X Z A c (coconeMVert ρ X A ψ) ≫
        (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩)
    rw [reassoc_of% hmc, ← Category.assoc, ← CategoryTheory.Functor.map_comp]
    have hnat' := (Z.val.mapId U).hom.toNatTrans.naturality
      (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ψ) ≫
        (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩))
    change (Z.val.map (𝟙 U)).toFunctor.map
        (coconeDescentMap ρ X Z A c (coconeMVert ρ X A ψ) ≫
          (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩)) ≫
        (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩) =
      (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, y⟩) ≫
        coconeDescentMap ρ X Z A c (coconeMVert ρ X A ψ) ≫
        (Z.val.mapId U).hom.toNatTrans.app (coconeDescentObj ρ X Z A c ⟨U.as.unop, z⟩) at hnat'
    exact hnat'

end DescentHelpers

end HodgeAtoms.Stack.TorsorCoconeDescent
