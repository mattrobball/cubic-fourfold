module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.CategoryTheory.Sites.RegularEpi
public import Mathlib.CategoryTheory.Sites.PreservesLimits
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.stacks_02WW_bridge
public import StacksFrontier.AlgebraicGeometry.Groupoids.Basic
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.GroupoidSchemeRealization
public import StacksFrontier.AlgebraicGeometry.Stacks.EtaleLocalStructureRealization
public import StacksFrontier.AlgebraicGeometry.Stacks.SmallQuotientStackMap
public import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.Quotient.QuotientStackDiagonal
public import StacksFrontier.AlgebraicGeometry.Stacks.IntegralQuasiSeparatedStack
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.KeelMoriTheorem
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMori.ModuliFiniteType
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.ModuliSpaceSeparation
public import StacksFrontier.AlgebraicGeometry.Stacks.ModuliSeparation.SpaceSeparationBridge
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackModuliSpace
public import StacksFrontier.AlgebraicGeometry.Stacks.VersalSituationBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.CoproductAlgebraic
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteAffineProper
public import StacksFrontier.AlgebraicGeometry.Spaces.FiniteProperQuasiFinite
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.PointsOfFiniteType
public import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedCoherentEquivalence
public import StacksFrontier.AlgebraicGeometry.Stacks.KeelMoriEtaleLocal.GeometricPoints
public import StacksFrontier.AlgebraicGeometry.Stacks.QuotientProjectionEtaleGroupoidScheme
public import StacksFrontier.AlgebraicGeometry.Stacks.ClassifyingStackUniversallyInjective
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.StandardCoverings
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.Continuous
public import StacksFrontier.SetTheory.Cardinal.StrongPrelimitCofinality
public import StacksFrontier.AlgebraicGeometry.Stacks.CancelTwoFibreProductAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.LiftingAffinesRestriction
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsAlgebraicSpaceStack
public import StacksFrontier.AlgebraicGeometry.Stacks.NoetherianPointsAlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.PointsEquivalenceHomeomorph
public import StacksFrontier.AlgebraicGeometry.Stacks.SurjectiveBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.SmoothAlgebraicStackBaseChange
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationEquivalenceInvariance
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge_quotient

/-!
# Keel–Mori bridge, part 2: the coarse map is closed

Split out of `stacks_keel_mori_bridge` (compile time). The coarse moduli map of the
small-site Keel–Mori quotient of an étale groupoid realization is a closed map.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry Cardinal
open _root_.Stacks.AlgebraicGeometry.Stack AlgebraicGeometry.Space

namespace HodgeAtoms.Stack.StacksKeelMoriBridge

universe u

local instance (priority := high) hasPullbacks_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_KeelMoriBridge
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

private lemma eqToHom_comp_eq {C : Type*} [Category C] {X Y Z : C}
    (h₁ : X = Y) (h₂ : Y = Z) (h₃ : X = Z) :
    eqToHom h₁ ≫ eqToHom h₂ = eqToHom h₃ := by
  subst h₁; subst h₂; simp

private lemma eqToHom_cancel_mid {C : Type*} [Category C] {A B C₁ D E F : C}
    (h₁ : A = B) (f : B ⟶ C₁) (h₂ : C₁ = D) (h₃ : D = E) (h₄ : E = F)
    (h₁' : A = B) (h₂' : C₁ = F) :
    (eqToHom h₁ ≫ f ≫ eqToHom h₂) ≫ eqToHom h₃ ≫ eqToHom h₄ =
      eqToHom h₁' ≫ f ≫ eqToHom h₂' := by
  subst h₁; subst h₂; subst h₃; subst h₄; simp

private lemma eqToHom_cancel_left2 {C : Type*} [Category C] {A B C₁ D : C}
    (h₁ : A = B) (h₂ : B = A) (f : A ⟶ C₁) (g : C₁ ⟶ D) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f) ≫ g = f ≫ g := by
  subst h₁; simp

private lemma eqToHom_id_eqToHom {C : Type*} [Category C] {X Y Z W : C}
    (h₁ : X = Y) (h₂ : Y = Z) (h₃ : Z = W) :
    eqToHom (h₁.trans h₂) ≫ 𝟙 Z ≫ eqToHom h₃ =
      eqToHom h₁ ≫ eqToHom (h₂.trans h₃) := by
  subst h₁; subst h₂; subst h₃; simp

private lemma eqToHom_cancel_pair {C : Type*} [Category C] {A B C₁ D E : C}
    (h₁ : A = B) (h₂ : C₁ = B) (f : B ⟶ D) (h₃ : D = E) :
    (eqToHom h₁ ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫ f ≫ eqToHom h₃ =
      eqToHom h₁ ≫ f ≫ eqToHom h₃ := by
  subst h₁; subst h₂; subst h₃; simp

private lemma eqToHom_cancel_inv_id {C : Type*} [Category C] {A B C₁ : C}
    (h₁ : A = B) (h₂ : C₁ = B) :
    (eqToHom h₁ ≫ eqToHom h₂.symm) ≫ eqToHom h₂ ≫ 𝟙 B ≫ eqToHom h₁.symm = 𝟙 A := by
  subst h₁; subst h₂; simp

private lemma eqToHom_reassoc {C : Type*} [Category C] {A B C₁ D E F : C}
    (h₁ : A = B) (h₂ : B = C₁) (h₃ : C₁ = B) (f : B ⟶ D) (h₄ : D = E) (h₅ : E = F) :
    eqToHom (h₁.trans h₂) ≫ (eqToHom h₃ ≫ f ≫ eqToHom h₄) ≫ eqToHom h₅ =
      eqToHom h₁ ≫ f ≫ eqToHom (h₄.trans h₅) := by
  subst h₁; subst h₂; subst h₄; subst h₅; simp

/-- Saturation step for `keelMori_closedMap_of_groupoid`: if two points of `P` have the same image
in `|𝒵|` along `α`, then `H`-saturation of `C_P` implies `x₁ ∈ C_P ↔ x₂ ∈ C_P`. -/
private lemma keelMori_closedMap_of_groupoid_sat
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A)
    (hH : IsAlgebraicStack B S hS (quotientStack H))
    (T_B P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (pU_B : yoneda.obj P_B ⟶ H.objects.obj) (pT_B : P_B ⟶ T_B)
    (𝒵 : AlgebraicStacks.{u, u} B S hS)
    (pr₁ : 𝒵 ⟶ algebraicSpaceStack.{u, u} B S hS (yoneda.obj T_B)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B))
    (pr₂ : 𝒵 ⟶ smallAlgebraicQuotientStack.{u, u} H hH)
    (α : algebraicSpaceStack.{u, u} B S hS (yoneda.obj P_B)
      (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B) ⟶ 𝒵)
    (hα_pr₁ : α ≫ pr₁ ≅
      (algebraicSpaceStackFunctor.{u, u} B S hS).map
        (⟨yoneda.map pT_B⟩ : (⟨yoneda.obj P_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶
          ⟨yoneda.obj T_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B⟩))
    (hα_pr₂ : α ≫ pr₂ ≅
      (algebraicSpaceStackFunctor.{u, u} B S hS).map
        (⟨pU_B⟩ : (⟨yoneda.obj P_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶
          H.objects) ≫
      quotientStackModelProjection.{u, u} B S hS A H (smallAlgebraicQuotientStack.{u, u} H hH)
        (smallQuotientStackEquivalenceOver H))
    (C_P : Set ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B))
    (hC_sat : ∀ (K : Type u) [Field K] (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V ≅ Spec (.of K))
      (z₁_B z₂_B : V ⟶ P_B) (r_inv : H.arrows.obj.obj (op V)),
      z₁_B ≫ pT_B = z₂_B ≫ pT_B →
      H.source.hom.app (op V) r_inv = pU_B.app (op V) z₁_B →
      H.target.hom.app (op V) r_inv = pU_B.app (op V) z₂_B →
      ∀ pt : Spec (.of K),
        (eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B).base pt ∈ C_P ↔
          (eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B).base pt ∈ C_P)
    (x₁ x₂ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B)
    (x₁_sp x₂_sp : Stacks.AlgebraicGeometry.Space.points B S hS (yoneda.obj P_B))
    (hx₁_sp : Stacks.AlgebraicGeometry.Space.pointsToScheme B S hS P_B x₁_sp = x₁)
    (hx₂_sp : Stacks.AlgebraicGeometry.Space.pointsToScheme B S hS P_B x₂_sp = x₂)
    (hβeq : AlgebraicStacks.pointsMap B S hS α
        (spacePointMap B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
          (BasedFunctor.id _) x₁_sp) =
      AlgebraicStacks.pointsMap B S hS α
        (spacePointMap B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
          (BasedFunctor.id _) x₂_sp)) :
    x₁ ∈ C_P ↔ x₂ ∈ C_P := by
  let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
  let 𝒰_st := algebraicSpaceStack.{u, u} B S hS H.objects.obj H.objects.property
  let 𝒯_st := algebraicSpaceStack.{u, u} B S hS (yoneda.obj T_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B)
  let 𝒫_st := algebraicSpaceStack.{u, u} B S hS (yoneda.obj P_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B)
  let p : 𝒰_st ⟶ 𝒳 := quotientStackModelProjection.{u, u} B S hS A H 𝒳 (smallQuotientStackEquivalenceOver H)
  let fst_P : 𝒫_st ⟶ 𝒯_st := (algebraicSpaceStackFunctor.{u, u} B S hS).map
    (⟨yoneda.map pT_B⟩ : (⟨yoneda.obj P_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) ⟶
      ⟨yoneda.obj T_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B⟩)
  obtain ⟨fp₁, hfp₁⟩ := Stacks.AlgebraicGeometry.Space.exists_fieldValuedPoint_schemePoint_eq B S hS P_B x₁
  obtain ⟨fp₂, hfp₂⟩ := Stacks.AlgebraicGeometry.Space.exists_fieldValuedPoint_schemePoint_eq B S hS P_B x₂
  have hsp₁ : x₁_sp = fp₁.class B S hS (yoneda.obj P_B) := by
    let _ := Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj P_B)
    exact (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS P_B).injective (by
      rw [Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply,
        Stacks.AlgebraicGeometry.Space.pointsToScheme_class, hx₁_sp, hfp₁])
  have hsp₂ : x₂_sp = fp₂.class B S hS (yoneda.obj P_B) := by
    let _ := Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj P_B)
    exact (Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS P_B).injective (by
      rw [Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply,
        Stacks.AlgebraicGeometry.Space.pointsToScheme_class, hx₂_sp, hfp₂])
  let sfp₁ : FieldValuedPoint B S hS 𝒫_st.val.val :=
    spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp₁
  let sfp₂ : FieldValuedPoint B S hS 𝒫_st.val.val :=
    spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp₂
  have heq_cls : pointClass B S hS 𝒵.val.val 𝒵.val.property
        (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₁) =
      pointClass B S hS 𝒵.val.val 𝒵.val.property
        (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₂) := by
    have h1 : AlgebraicStacks.pointsMap B S hS α
          (spacePointMap B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
            (BasedFunctor.id _) x₁_sp) =
        pointClass B S hS 𝒵.val.val 𝒵.val.property
          (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₁) := by
      rw [hsp₁]
      exact congrArg (AlgebraicStacks.pointsMap B S hS α)
        (spacePointMap_class B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
          (BasedFunctor.id _) fp₁)
    have h2 : AlgebraicStacks.pointsMap B S hS α
          (spacePointMap B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
            (BasedFunctor.id _) x₂_sp) =
        pointClass B S hS 𝒵.val.val 𝒵.val.property
          (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₂) := by
      rw [hsp₂]
      exact congrArg (AlgebraicStacks.pointsMap B S hS α)
        (spacePointMap_class B S hS (yoneda.obj P_B) (fibredCategory B S hS (yoneda.obj P_B))
          (BasedFunctor.id _) fp₂)
    exact h1.symm.trans (hβeq.trans h2)
  obtain ⟨r_pt, ⟨φ₁⟩, ⟨φ₂⟩⟩ :=
    (class_eq_class_iff_hasCommonExtension B S hS 𝒵.val.val 𝒵.val.property _ _).1 heq_cls
  let K := r_pt.carrier
  let _ : Field K := r_pt.field
  let V : Stacks.AlgebraicGeometry.BigFppfOver B S hS := r_pt.base
  let g₁ : V ⟶ fp₁.siteObject := eqToHom r_pt.over.symm ≫ 𝒵.val.val.p.map φ₁ ≫
    eqToHom (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₁).over
  let g₂ : V ⟶ fp₂.siteObject := eqToHom r_pt.over.symm ≫ 𝒵.val.val.p.map φ₂ ≫
    eqToHom (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp₂).over
  let z₁_B : V ⟶ P_B := g₁ ≫ fp₁.value
  let z₂_B : V ⟶ P_B := g₂ ≫ fp₂.value
  have hz₁_hit : ∀ pt : Spec (.of K),
      (r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B).base pt = x₁ := by
    intro pt
    have hsub : Subsingleton ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj fp₁.siteObject) :=
      inferInstanceAs (Subsingleton (Spec (.of fp₁.carrier)))
    change ((r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g₁) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fp₁.value) pt = x₁
    have hpt : (r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g₁) pt =
        IsLocalRing.closedPoint fp₁.carrier := @Subsingleton.elim _ hsub _ _
    rw [Scheme.Hom.comp_apply, hpt]
    exact hfp₁
  have hz₂_hit : ∀ pt : Spec (.of K),
      (r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B).base pt = x₂ := by
    intro pt
    have hsub : Subsingleton ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj fp₂.siteObject) :=
      inferInstanceAs (Subsingleton (Spec (.of fp₂.carrier)))
    change ((r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g₂) ≫
      (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map fp₂.value) pt = x₂
    have hpt : (r_pt.isSpec.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map g₂) pt =
        IsLocalRing.closedPoint fp₂.carrier := @Subsingleton.elim _ hsub _ _
    rw [Scheme.Hom.comp_apply, hpt]
    exact hfp₂
  have hz_pT_B : z₁_B ≫ pT_B = z₂_B ≫ pT_B := by
    have hpr1_sec : ∀ (fp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj P_B))
        (φ : r_pt.obj ⟶ α.hom.hom.obj (spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp).obj),
        let g_fp : V ⟶ fp.siteObject := eqToHom r_pt.over.symm ≫ 𝒵.val.val.p.map φ ≫
          eqToHom (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom
            (spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp)).over
        (eqToHom ((Functor.congr_obj pr₁.hom.hom.w r_pt.obj).trans r_pt.over).symm :
          V ⟶ (pr₁.hom.hom.obj r_pt.obj).base) ≫ (pr₁.hom.hom.obj r_pt.obj).fiber.as =
          g_fp ≫ fp.value ≫ pT_B := by
      intro fp φ g_fp
      let sfp := spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp
      let h_comp : pr₁.hom.hom.obj r_pt.obj ⟶ fst_P.hom.hom.obj sfp.obj :=
        pr₁.hom.hom.toFunctor.map φ ≫ hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj
      have hbase : h_comp.base =
          eqToHom ((Functor.congr_obj pr₁.hom.hom.w r_pt.obj).trans r_pt.over) ≫ g_fp := by
        have h1 : (pr₁.hom.hom.toFunctor.map φ).base =
            eqToHom (Functor.congr_obj pr₁.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom (Functor.congr_obj pr₁.hom.hom.w (α.hom.hom.obj sfp.obj)).symm := by
          have hw := Functor.congr_hom pr₁.hom.hom.w φ
          change (pr₁.hom.hom.toFunctor.map φ).base = _ at hw
          exact hw
        have h2 : (hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj).base =
            eqToHom (Functor.congr_obj pr₁.hom.hom.w (α.hom.hom.obj sfp.obj)) ≫
            eqToHom (Functor.congr_obj α.hom.hom.w sfp.obj) := by
          have hl : 𝒯_st.val.val.p.IsHomLift (𝟙 fp.siteObject)
              (hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj) :=
            hα_pr₁.hom.hom.hom.isHomLift rfl
          have hfac := IsHomLift.fac' 𝒯_st.val.val.p (𝟙 fp.siteObject)
            (hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj)
          change (hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj).base = _ at hfac
          rw [hfac, Category.id_comp, eqToHom_trans]
          exact (eqToHom_comp_eq _ _ _).symm
        change (pr₁.hom.hom.toFunctor.map φ).base ≫ (hα_pr₁.hom.hom.hom.toNatTrans.app sfp.obj).base = _
        rw [h1, h2]
        dsimp only [g_fp]
        have hL : (eqToHom (Functor.congr_obj pr₁.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
              eqToHom (Functor.congr_obj pr₁.hom.hom.w (α.hom.hom.obj sfp.obj)).symm) ≫
            eqToHom (Functor.congr_obj pr₁.hom.hom.w (α.hom.hom.obj sfp.obj)) ≫
            eqToHom (Functor.congr_obj α.hom.hom.w sfp.obj) =
            eqToHom (Functor.congr_obj pr₁.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom (Functor.congr_obj α.hom.hom.w sfp.obj) :=
          eqToHom_cancel_mid _ _ _ _ _ _ _
        have hR : eqToHom ((Functor.congr_obj pr₁.hom.hom.w r_pt.obj).trans r_pt.over) ≫
            eqToHom r_pt.over.symm ≫ 𝒵.val.val.p.map φ ≫
            eqToHom (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom sfp).over =
            eqToHom (Functor.congr_obj pr₁.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom (Functor.congr_obj α.hom.hom.w sfp.obj) := by
          rw [← Category.assoc, eqToHom_comp_eq _ _ (Functor.congr_obj pr₁.hom.hom.w r_pt.obj)]
          rfl
        exact hL.trans hR.symm
      have hfib : (pr₁.hom.hom.obj r_pt.obj).fiber.as =
          h_comp.base ≫ (fst_P.hom.hom.obj sfp.obj).fiber.as :=
        Discrete.eq_of_hom h_comp.fiber
      have hPsq_fib : (fst_P.hom.hom.obj sfp.obj).fiber.as = fp.value ≫ pT_B := rfl
      rw [hfib, hPsq_fib, hbase]
      exact eqToHom_cancel_left2 _ _ _ _
    have h1 := hpr1_sec fp₁ φ₁
    have h2 := hpr1_sec fp₂ φ₂
    exact h1.symm.trans h2
  have hex_r_inv : ∃ r_inv : H.arrows.obj.obj (op V),
      H.source.hom.app (op V) r_inv = pU_B.app (op V) z₁_B ∧
      H.target.hom.app (op V) r_inv = pU_B.app (op V) z₂_B := by
    have hvert : ∀ (fp : Stacks.AlgebraicGeometry.Space.FieldValuedPoint B S hS (yoneda.obj P_B))
        (φ : r_pt.obj ⟶ α.hom.hom.obj (spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp).obj),
        let g_fp : V ⟶ fp.siteObject := eqToHom r_pt.over.symm ≫ 𝒵.val.val.p.map φ ≫
          eqToHom (fieldValuedPointMap B S hS 𝒫_st.val.val α.hom.hom
            (spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp)).over
        ∃ u : pr₂.hom.hom.obj r_pt.obj ⟶ p.hom.hom.obj ⟨V, Discrete.mk (pU_B.app (op V) (g_fp ≫ fp.value))⟩,
          𝒳.val.val.p.IsHomLift (𝟙 V) u := by
      intro fp φ g_fp
      let sfp := spaceFieldValuedPoint B S hS (yoneda.obj P_B) fp
      let objV : 𝒰_st.val.val.obj := ⟨V, Discrete.mk (pU_B.app (op V) (g_fp ≫ fp.value))⟩
      let objF : 𝒰_st.val.val.obj := ⟨fp.siteObject, Discrete.mk (pU_B.app (op fp.siteObject) fp.value)⟩
      let ψ : pr₂.hom.hom.obj r_pt.obj ⟶ p.hom.hom.obj objF :=
        pr₂.hom.hom.toFunctor.map φ ≫ hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj
      have hnat_pU : H.objects.obj.map g_fp.op (pU_B.app (op fp.siteObject) fp.value) =
          pU_B.app (op V) (g_fp ≫ fp.value) :=
        (congrArg (fun k => k fp.value) (pU_B.naturality g_fp.op)).symm
      let c_U : objV ⟶ objF :=
        (Stacks.CategoryTheory.PresheafOfCategories.homEquiv _ _ _).symm
          ⟨g_fp, eqToHom (congrArg Discrete.mk hnat_pU.symm)⟩
      let c : p.hom.hom.obj objV ⟶ p.hom.hom.obj objF := p.hom.hom.toFunctor.map c_U
      have hc_base : 𝒳.val.val.p.map c =
          eqToHom (Functor.congr_obj p.hom.hom.w objV) ≫ g_fp ≫
          eqToHom (Functor.congr_obj p.hom.hom.w objF).symm := by
        have hw := Functor.congr_hom p.hom.hom.w c_U
        change 𝒳.val.val.p.map c = eqToHom (Functor.congr_obj p.hom.hom.w objV) ≫
          g_fp ≫ eqToHom (Functor.congr_obj p.hom.hom.w objF).symm at hw
        exact hw
      have hψ_base : 𝒳.val.val.p.map ψ =
          eqToHom ((Functor.congr_obj pr₂.hom.hom.w r_pt.obj).trans r_pt.over) ≫ g_fp ≫
          eqToHom (Functor.congr_obj p.hom.hom.w objF).symm := by
        have h1 : 𝒳.val.val.p.map (pr₂.hom.hom.toFunctor.map φ) =
            eqToHom (Functor.congr_obj pr₂.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom (Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj)).symm :=
          Functor.congr_hom pr₂.hom.hom.w φ
        have hl : 𝒳.val.val.p.IsHomLift (𝟙 fp.siteObject)
            (hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj) :=
          hα_pr₂.hom.hom.hom.isHomLift rfl
        have h2 : 𝒳.val.val.p.map (hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj) =
            eqToHom ((Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj)).trans
              (Functor.congr_obj α.hom.hom.w sfp.obj)) ≫
            𝟙 fp.siteObject ≫ eqToHom (Functor.congr_obj p.hom.hom.w objF).symm :=
          IsHomLift.fac' 𝒳.val.val.p (𝟙 fp.siteObject)
            (hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj)
        have h2' : 𝒳.val.val.p.map (hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj) =
            eqToHom (Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj)) ≫
            eqToHom ((Functor.congr_obj α.hom.hom.w sfp.obj).trans
              (Functor.congr_obj p.hom.hom.w objF).symm) :=
          h2.trans (eqToHom_id_eqToHom
            (Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj))
            (Functor.congr_obj α.hom.hom.w sfp.obj)
            (Functor.congr_obj p.hom.hom.w objF).symm)
        have hcomp : 𝒳.val.val.p.map ψ =
            𝒳.val.val.p.map (pr₂.hom.hom.toFunctor.map φ) ≫
            𝒳.val.val.p.map (hα_pr₂.hom.hom.hom.toNatTrans.app sfp.obj) :=
          CategoryTheory.Functor.map_comp 𝒳.val.val.p _ _
        have hL : (eqToHom (Functor.congr_obj pr₂.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
              eqToHom (Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj)).symm) ≫
            eqToHom (Functor.congr_obj pr₂.hom.hom.w (α.hom.hom.obj sfp.obj)) ≫
            eqToHom ((Functor.congr_obj α.hom.hom.w sfp.obj).trans
              (Functor.congr_obj p.hom.hom.w objF).symm) =
            eqToHom (Functor.congr_obj pr₂.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom ((Functor.congr_obj α.hom.hom.w sfp.obj).trans
              (Functor.congr_obj p.hom.hom.w objF).symm) :=
          eqToHom_cancel_mid _ _ _ _ _ _ _
        have hR : eqToHom ((Functor.congr_obj pr₂.hom.hom.w r_pt.obj).trans r_pt.over) ≫ g_fp ≫
            eqToHom (Functor.congr_obj p.hom.hom.w objF).symm =
            eqToHom (Functor.congr_obj pr₂.hom.hom.w r_pt.obj) ≫ 𝒵.val.val.p.map φ ≫
            eqToHom ((Functor.congr_obj α.hom.hom.w sfp.obj).trans
              (Functor.congr_obj p.hom.hom.w objF).symm) :=
          eqToHom_reassoc
            (Functor.congr_obj pr₂.hom.hom.w r_pt.obj) r_pt.over r_pt.over.symm
            (𝒵.val.val.p.map φ) (Functor.congr_obj α.hom.hom.w sfp.obj)
            (Functor.congr_obj p.hom.hom.w objF).symm
        exact hcomp.trans ((congrArg₂ (· ≫ ·) h1 h2').trans (hL.trans hR.symm))
      let g_id : 𝒳.val.val.p.obj (pr₂.hom.hom.obj r_pt.obj) ⟶
          𝒳.val.val.p.obj (p.hom.hom.obj objV) :=
        eqToHom ((Functor.congr_obj pr₂.hom.hom.w r_pt.obj).trans r_pt.over) ≫
          eqToHom (Functor.congr_obj p.hom.hom.w objV).symm
      have hbase_eq : g_id ≫ 𝒳.val.val.p.map c = 𝒳.val.val.p.map ψ :=
        (congrArg (g_id ≫ ·) hc_base).trans ((eqToHom_cancel_pair _ _ _ _).trans hψ_base.symm)
      obtain ⟨u, ⟨hu_lift, _⟩, _⟩ := 𝒳.val.isFiberedInGroupoids.unique_lift c ψ g_id hbase_eq
      refine ⟨u, ?_⟩
      have hdom : 𝒳.val.val.p.obj (pr₂.hom.hom.obj r_pt.obj) = V :=
        (Functor.congr_obj pr₂.hom.hom.w r_pt.obj).trans r_pt.over
      have hcod : 𝒳.val.val.p.obj (p.hom.hom.obj objV) = V :=
        Functor.congr_obj p.hom.hom.w objV
      exact IsHomLift.of_fac' 𝒳.val.val.p (𝟙 V) u hdom hcod (hu_lift.trans (by
        exact congrArg (eqToHom hdom ≫ ·) (Category.id_comp _).symm))
    obtain ⟨u₁, hu₁⟩ := hvert fp₁ φ₁
    obtain ⟨u₂, hu₂⟩ := hvert fp₂ φ₂
    let objV₁ : 𝒰_st.val.val.obj := ⟨V, Discrete.mk (pU_B.app (op V) z₁_B)⟩
    have hdom_z : 𝒳.val.val.p.obj (pr₂.hom.hom.obj r_pt.obj) = V :=
      (Functor.congr_obj pr₂.hom.hom.w r_pt.obj).trans r_pt.over
    have hcod₁ : 𝒳.val.val.p.obj (p.hom.hom.obj objV₁) = V :=
      Functor.congr_obj p.hom.hom.w objV₁
    let g_inv : 𝒳.val.val.p.obj (p.hom.hom.obj objV₁) ⟶
        𝒳.val.val.p.obj (pr₂.hom.hom.obj r_pt.obj) :=
      eqToHom hcod₁ ≫ eqToHom hdom_z.symm
    have hbase_inv : g_inv ≫ 𝒳.val.val.p.map u₁ = 𝒳.val.val.p.map (𝟙 _) :=
      (congrArg (g_inv ≫ ·) (IsHomLift.fac' 𝒳.val.val.p (𝟙 V) u₁)).trans
        ((eqToHom_cancel_inv_id hcod₁ hdom_z).trans
          (CategoryTheory.Functor.map_id 𝒳.val.val.p _).symm)
    obtain ⟨u₁_inv, ⟨hu₁_inv_lift, _⟩, _⟩ :=
      𝒳.val.isFiberedInGroupoids.unique_lift u₁ (𝟙 _) g_inv hbase_inv
    have hu₁_inv : 𝒳.val.val.p.IsHomLift (𝟙 V) u₁_inv :=
      IsHomLift.of_fac' 𝒳.val.val.p (𝟙 V) u₁_inv hcod₁ hdom_z (hu₁_inv_lift.trans (by
        exact congrArg (eqToHom hcod₁ ≫ ·) (Category.id_comp _).symm))
    let α_X : p.hom.hom.obj ⟨V, Discrete.mk (pU_B.app (op V) z₁_B)⟩ ⟶
        p.hom.hom.obj ⟨V, Discrete.mk (pU_B.app (op V) z₂_B)⟩ := u₁_inv ≫ u₂
    have hα_X : 𝒳.val.val.p.IsHomLift (𝟙 V) α_X := by
      have hcomp := @IsHomLift.comp _ _ _ _ 𝒳.val.val.p _ _ _ _ _ _ (𝟙 V) (𝟙 V) _ _ hu₁_inv hu₂
      rwa [Category.id_comp] at hcomp
    let eqH := smallQuotientStackEquivalence H
    let y₁ := (pointwiseToQuotientStack H).obj ⟨V, pU_B.app (op V) z₁_B⟩
    let y₂ := (pointwiseToQuotientStack H).obj ⟨V, pU_B.app (op V) z₂_B⟩
    let m_q : y₁ ⟶ y₂ :=
      eqH.counitIso.inv.toNatTrans.app y₁ ≫ eqH.functor.toFunctor.map α_X ≫
        eqH.counitIso.hom.toNatTrans.app y₂
    have hm_q : (quotientStack H).p.IsHomLift (𝟙 V) m_q := by
      have h1 : (quotientStack H).p.IsHomLift (𝟙 V) (eqH.counitIso.inv.toNatTrans.app y₁) :=
        eqH.counitIso.inv.isHomLift rfl
      have h2 : (quotientStack H).p.IsHomLift (𝟙 V) (eqH.functor.toFunctor.map α_X) :=
        Stacks.CategoryTheory.Functor.isHomLift_map_of_comp_eq eqH.functor.w (𝟙 V) α_X
      have h3 : (quotientStack H).p.IsHomLift (𝟙 V) (eqH.counitIso.hom.toNatTrans.app y₂) :=
        eqH.counitIso.hom.isHomLift rfl
      have h23 : (quotientStack H).p.IsHomLift (𝟙 V ≫ 𝟙 V)
          (eqH.functor.toFunctor.map α_X ≫ eqH.counitIso.hom.toNatTrans.app y₂) :=
        @IsHomLift.comp _ _ _ _ (quotientStack H).p _ _ _ _ _ _ (𝟙 V) (𝟙 V) _ _ h2 h3
      rw [Category.id_comp] at h23
      have h123 : (quotientStack H).p.IsHomLift (𝟙 V ≫ 𝟙 V) m_q :=
        @IsHomLift.comp _ _ _ _ (quotientStack H).p _ _ _ _ _ _ (𝟙 V) (𝟙 V) _ _ h1 h23
      rwa [Category.id_comp] at h123
    obtain ⟨arr, -⟩ := exists_evaluationArrow H V (pU_B.app (op V) z₁_B) (pU_B.app (op V) z₂_B) m_q hm_q
    let pg := (H.pointwiseGroupoid (op V)).some
    let r_sub := (pg.arrowEquiv (pU_B.app (op V) z₁_B) (pU_B.app (op V) z₂_B)) arr
    exact ⟨r_sub.val, r_sub.property.1, r_sub.property.2⟩
  obtain ⟨r_inv, hr_s, hr_t⟩ := hex_r_inv
  let pt0 : Spec (.of K) := IsLocalRing.closedPoint K
  rw [← hz₁_hit pt0, ← hz₂_hit pt0]
  exact hC_sat K V r_pt.isSpec z₁_B z₂_B r_inv hz_pT_B hr_s hr_t pt0

/-- Core closed-map lemma for an opaque groupoid in algebraic spaces `H` over `B` (avoiding
unfolding `G.realization` during `isDefEq`): for a universal homeomorphism `f_B : 𝒳 ⟶ M_B`, the
image in `T` of any closed `H`-saturated subset `C_P ⊆ P = U ×_{M_B} T` is closed in `T`. -/
private lemma keelMori_closedMap_of_groupoid
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    {A : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS} (H : Stacks.AlgebraicGeometry.GroupoidInAlgebraicSpaces B S hS A)
    (hH : IsAlgebraicStack B S hS (quotientStack H))
    (hflat_s : Stacks.AlgebraicGeometry.Space.IsFlat B S hS H.source.hom)
    (hflat_t : Stacks.AlgebraicGeometry.Space.IsFlat B S hS H.target.hom)
    (hlfp_s : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS H.source.hom)
    (hlfp_t : Stacks.AlgebraicGeometry.Space.IsLocallyOfFinitePresentation B S hS H.target.hom)
    (hsSm : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS H.source)
    (M_B : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
    (f_B : smallAlgebraicQuotientStack.{u, u} H hH ⟶
      algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property)
    (hUH : UniversalHomeomorphism B S hS f_B)
    (T_B P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (g_B : yoneda.obj T_B ⟶ M_B.obj)
    (pU_B : yoneda.obj P_B ⟶ H.objects.obj) (pT_B : P_B ⟶ T_B)
    (hpb : IsPullback pU_B (yoneda.map pT_B)
      (restrictedMorphism H (BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom)).hom
      g_B)
    (C_P : Set ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B))
    (hC_closed : IsClosed C_P)
    (hC_sat : ∀ (K : Type u) [Field K] (V : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (eV : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj V ≅ Spec (.of K))
      (z₁_B z₂_B : V ⟶ P_B) (r_inv : H.arrows.obj.obj (op V)),
      z₁_B ≫ pT_B = z₂_B ≫ pT_B →
      H.source.hom.app (op V) r_inv = pU_B.app (op V) z₁_B →
      H.target.hom.app (op V) r_inv = pU_B.app (op V) z₂_B →
      ∀ pt : Spec (.of K),
        (eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B).base pt ∈ C_P ↔
          (eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B).base pt ∈ C_P) :
    IsClosed (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B).base '' C_P) := by
  classical
  let 𝒳 := smallAlgebraicQuotientStack.{u, u} H hH
  let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
    BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom
  let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
  let 𝒰_sp : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := H.objects
  let 𝒯_sp : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := ⟨yoneda.obj T_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B⟩
  let 𝒫_sp : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS := ⟨yoneda.obj P_B, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B⟩
  let 𝒰_st := algebraicSpaceStack.{u, u} B S hS H.objects.obj H.objects.property
  let 𝒯_st := algebraicSpaceStack.{u, u} B S hS (yoneda.obj T_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B)
  let 𝒫_st := algebraicSpaceStack.{u, u} B S hS (yoneda.obj P_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B)
  -- Step 1: Smooth surjective projection `p : 𝒰_st ⟶ 𝒳` with `p ≫ f_B = φ_st`.
  let e_H : Stacks.StacksRepresentableCFG.EquivalenceOver (quotientStack H).p 𝒳.val.val.p :=
    smallQuotientStackEquivalenceOver H
  let p : 𝒰_st ⟶ 𝒳 := quotientStackModelProjection.{u, u} B S hS _ H 𝒳 e_H
  have hp_rep : IsRepresentableByAlgebraicSpaces B S hS p.hom.hom :=
    isRepresentableByAlgebraicSpaces_quotientStackModelProjection H 𝒳 e_H
  obtain ⟨-, hp_surj, -, -⟩ := quotientModelAtlasFppf H 𝒳 e_H hflat_s hflat_t hlfp_s hlfp_t
  have hpSmRel : HasRelativeProperty.{u, u, u + 1, u} B S hS (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS)
      p.hom hp_rep :=
    hasRelativeProperty_quotientStackModelProjection H 𝒳 e_H (Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS) hsSm
  have hp_sm : AlgebraicStacks.IsSmooth B S hS p :=
    hasPropertyOnSomeSmoothDiagram_of_hasRelativeProperty.{u, u, u} B S hS
      (fun _ _ m => Stacks.AlgebraicGeometry.Space.IsSmooth B S hS m) 𝒳.property p.hom hp_rep hpSmRel
  let g_st : 𝒯_st ⟶ algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property :=
    (algebraicSpaceStackFunctor.{u, u} B S hS).map (⟨g_B⟩ : 𝒯_sp ⟶ M_B)
  let φ_st : 𝒰_st ⟶ algebraicSpaceStack.{u, u} B S hS M_B.obj M_B.property :=
    (algebraicSpaceStackFunctor.{u, u} B S hS).map (⟨φ⟩ : 𝒰_sp ⟶ M_B)
  have hp_fB_eq : p ≫ f_B = φ_st := by
    have hspec : BasedFunctor.comp (quotientStackProjection H) f_q =
        (associatedMap B S hS φ).val.hom := restrictedMorphism_spec H f_q
    change Bicategory.InducedBicategory.mkHom (Bicategory.InducedBicategory.mkHom
        (BasedFunctor.comp (quotientStackProjection H) f_q)) = φ_st
    rw [hspec]; rfl
  let θ : p ≫ f_B ≅ φ_st := eqToIso hp_fB_eq
  -- Step 2: Form the iterated 2-fibre product `𝒬 = (𝒯_st ×_{M_B} 𝒳) ×_𝒳 𝒰_st` and compare with `𝒫_st`.
  let sq₁ := twoFibreProductSquareAlgebraicStacks B S hS g_st f_B
  let 𝒵 := sq₁.pt
  let pr₁ : 𝒵 ⟶ 𝒯_st := sq₁.fst
  let pr₂ : 𝒵 ⟶ 𝒳 := sq₁.snd
  have hsq₁ : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct sq₁ :=
    isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS g_st f_B
  have hHomeo_pr₁ : @IsHomeomorph _ _ (pointTopology B S hS 𝒵.val) (pointTopology B S hS 𝒯_st.val)
      (AlgebraicStacks.pointsMap B S hS pr₁) := hUH 𝒯_st g_st sq₁ hsq₁
  let sq₂ := twoFibreProductSquareAlgebraicStacks B S hS pr₂ p
  let 𝒬 := sq₂.pt
  let b₁ : 𝒬 ⟶ 𝒵 := sq₂.fst
  let b₂ : 𝒬 ⟶ 𝒰_st := sq₂.snd
  have hsq₂ : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct sq₂ :=
    isTwoFibreProduct_twoFibreProductSquareAlgebraicStacks B S hS pr₂ p
  have hb₁_sm : AlgebraicStacks.IsSmooth B S hS b₁ :=
    AlgebraicStacks.isSmooth_baseChange B S hS p pr₂ sq₂ hsq₂ hp_sm
  have hb₁_open : @IsOpenMap _ _ (pointTopology B S hS 𝒬.val) (pointTopology B S hS 𝒵.val)
      (AlgebraicStacks.pointsMap B S hS b₁) :=
    AlgebraicStacks.isOpenMap_pointsMap_of_isSmooth B S hS b₁ hb₁_sm
  have hb₁_surj : IsSurjective B S hS b₁ :=
    isSurjective_of_isTwoFibreProduct B S hS sq₂.swap (Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_swap hsq₂) hp_surj
  let Csq := cancelSndSquareAlgebraicStacks B S hS g_st f_B p φ_st θ
  have hCsq : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct Csq :=
    isTwoFibreProduct_cancelSndSquareAlgebraicStacks B S hS g_st f_B p φ_st θ
  let Psq : Stacks.CategoryTheory.Bicategory.TwoCommSq g_st φ_st :=
    { pt := 𝒫_st
      fst := (algebraicSpaceStackFunctor.{u, u} B S hS).map (⟨yoneda.map pT_B⟩ : 𝒫_sp ⟶ 𝒯_sp)
      snd := (algebraicSpaceStackFunctor.{u, u} B S hS).map (⟨pU_B⟩ : 𝒫_sp ⟶ 𝒰_sp)
      iso := Bicategory.InducedBicategory.isoMk (fibredCategorySquare hpb.flip.w).iso }
  have hPsq : Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct Psq :=
    isTwoFibreProduct_of_isPullback.{u, u} (T := 𝒫_sp) (P := 𝒯_sp) (Q := 𝒰_sp) (R := M_B)
      (p := ⟨yoneda.map pT_B⟩) (q := ⟨pU_B⟩) (a := ⟨g_B⟩) (c := ⟨φ⟩) hpb.flip
  let m : Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom Psq Csq := _root_.Quotient.out (hCsq.from Psq)
  have hm_eq : Functor.IsEquivalence (Stacks.CategoryTheory.CatFiberedInGroupoids.homFunctor m.hom.hom) :=
    isEquivalence_of_isTwoFibreProduct_algebraicStacks B S hS hPsq hCsq m
  have hm_open : @IsOpenMap _ _ (pointTopology B S hS 𝒫_st.val) (pointTopology B S hS 𝒬.val)
      (AlgebraicStacks.pointsMap B S hS m.hom) :=
    isOpenMap_pointsMap_of_isEquivalence B S hS 𝒫_st.val 𝒬.val m.hom.hom.hom hm_eq
  have hm_surj : Function.Surjective (AlgebraicStacks.pointsMap B S hS m.hom) :=
    surjective_pointsMap_of_isEquivalence B S hS m.hom hm_eq
  let α : 𝒫_st ⟶ 𝒵 := m.hom ≫ b₁
  have hα_comp : AlgebraicStacks.pointsMap B S hS α =
      AlgebraicStacks.pointsMap B S hS b₁ ∘ AlgebraicStacks.pointsMap B S hS m.hom :=
    AlgebraicStacks.pointsMap_comp B S hS (f := m.hom) (g := b₁)
  have hα_open : @IsOpenMap _ _ (pointTopology B S hS 𝒫_st.val) (pointTopology B S hS 𝒵.val)
      (AlgebraicStacks.pointsMap B S hS α) := by
    rw [hα_comp]
    intro U hU
    rw [Set.image_comp]
    exact hb₁_open _ (hm_open _ hU)
  have hα_surj : Function.Surjective (AlgebraicStacks.pointsMap B S hS α) := by
    rw [hα_comp]; exact hb₁_surj.comp hm_surj
  -- Step 3: Transport to the schemes `P` and `T` via `Space.schemePointsHomeomorph` and `pointsHomeomorphSpace`.
  let _ := Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj P_B)
  let _ := Stacks.AlgebraicGeometry.Space.pointTopology B S hS (yoneda.obj T_B)
  let _ := pointTopology B S hS 𝒫_st.val
  let _ := pointTopology B S hS 𝒯_st.val
  let _ := pointTopology B S hS 𝒵.val
  let eP_sp := Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS P_B
  let eT_sp := Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS T_B
  let eP_st := pointsHomeomorphSpace.{u, u} B S hS (yoneda.obj P_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS P_B)
  let eT_st := pointsHomeomorphSpace.{u, u} B S hS (yoneda.obj T_B) (Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS T_B)
  let β : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B) → AlgebraicStacks.points B S hS 𝒵 :=
    fun x => AlgebraicStacks.pointsMap B S hS α (eP_st (eP_sp.symm x))
  let π_T : AlgebraicStacks.points B S hS 𝒵 → ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj T_B) :=
    fun z => eT_sp (eT_st.symm (AlgebraicStacks.pointsMap B S hS pr₁ z))
  have hβ_open : @IsOpenMap _ _ inferInstance (pointTopology B S hS 𝒵.val) β :=
    hα_open.comp (eP_st.isOpenMap.comp eP_sp.symm.isOpenMap)
  have hβ_surj : Function.Surjective β :=
    hα_surj.comp (eP_st.surjective.comp eP_sp.symm.surjective)
  have hπ_closed : @IsClosedMap _ _ (pointTopology B S hS 𝒵.val) inferInstance π_T :=
    eT_sp.isClosedMap.comp (eT_st.symm.isClosedMap.comp hHomeo_pr₁.isClosedMap)
  have hα_pr₁ : α ≫ pr₁ ≅ Psq.fst := (Bicategory.associator m.hom b₁ pr₁) ≪≫ m.isoFst.symm
  have hπ_β : ∀ x, π_T (β x) = ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B).base x := by
    intro x
    let sp := eP_sp.symm x
    have hcomp : AlgebraicStacks.pointsMap B S hS pr₁ (AlgebraicStacks.pointsMap B S hS α (eP_st sp)) =
        AlgebraicStacks.pointsMap B S hS Psq.fst (eP_st sp) := by
      have h1 : (AlgebraicStacks.pointsMap B S hS pr₁ ∘ AlgebraicStacks.pointsMap B S hS α) (eP_st sp) =
          AlgebraicStacks.pointsMap B S hS (α ≫ pr₁) (eP_st sp) :=
        congrFun (AlgebraicStacks.pointsMap_comp B S hS α pr₁).symm (eP_st sp)
      exact h1.trans (congrFun (AlgebraicStacks.pointsMap_eq_of_hom₂ B S hS hα_pr₁.hom) (eP_st sp))
    have hnat : AlgebraicStacks.pointsMap B S hS Psq.fst (eP_st sp) =
        eT_st (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj P_B) (yoneda.map pT_B) sp) := by
      have hpm : presheafMapOfBasedFunctor Psq.fst.hom.hom = yoneda.map pT_B := by
        ext W f; rfl
      have h := (spacePointMap_presheafMapOfBasedFunctor B S hS Psq.fst.hom.hom sp).symm
      rw [hpm] at h
      exact h
    change eT_sp (eT_st.symm (AlgebraicStacks.pointsMap B S hS pr₁
      (AlgebraicStacks.pointsMap B S hS α (eP_st sp)))) = _
    rw [hcomp, hnat, eT_st.symm_apply_apply]
    change Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS T_B
      (Stacks.AlgebraicGeometry.Space.pointsMap B S hS (yoneda.obj P_B) (yoneda.map pT_B)
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph B S hS P_B).symm x)) = _
    rw [Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Stacks.AlgebraicGeometry.Space.pointsToScheme_pointsMap_yoneda,
      ← Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply, Homeomorph.apply_symm_apply]
  -- Step 4: Verify `β`-saturation of `C_P` from `hC_sat` via `keelMori_closedMap_of_groupoid_sat`.
  have hα_pr₂ : α ≫ pr₂ ≅ Psq.snd ≫ p :=
    (Bicategory.associator m.hom b₁ pr₂) ≪≫
    (Bicategory.whiskerLeftIso m.hom sq₂.iso) ≪≫
    (Bicategory.associator m.hom b₂ p).symm ≪≫
    (Bicategory.whiskerRightIso m.isoSnd.symm p)
  have hsat : ∀ x₁ x₂ : (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B, β x₁ = β x₂ → (x₁ ∈ C_P ↔ x₂ ∈ C_P) :=
    fun x₁ x₂ hβeq =>
      keelMori_closedMap_of_groupoid_sat B hS H hH T_B P_B pU_B pT_B 𝒵 pr₁ pr₂ α
        hα_pr₁ hα_pr₂ C_P hC_sat x₁ x₂ (eP_sp.symm x₁) (eP_sp.symm x₂)
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply B S hS P_B _).symm.trans (eP_sp.apply_symm_apply x₁))
        ((Stacks.AlgebraicGeometry.Space.schemePointsHomeomorph_apply B S hS P_B _).symm.trans (eP_sp.apply_symm_apply x₂))
        hβeq
  -- Step 5: General topology concludes `IsClosed (pT '' C_P)`.
  have hcompl : (β '' C_P)ᶜ = β '' C_Pᶜ := by
    ext z
    constructor
    · intro hz
      obtain ⟨x, rfl⟩ := hβ_surj z
      exact ⟨x, fun hx => hz ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨x, hx, rfl⟩ ⟨x', hx', heq⟩
      exact hx ((hsat x x' heq.symm).2 hx')
  have hβC_closed : @IsClosed _ (pointTopology B S hS 𝒵.val) (β '' C_P) :=
    (@isOpen_compl_iff (AlgebraicStacks.points B S hS 𝒵) (β '' C_P)
      (pointTopology B S hS 𝒵.val)).1 (by
        rw [hcompl]
        exact hβ_open _ hC_closed.isOpen_compl)
  have himg : ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B).base '' C_P = π_T '' (β '' C_P) := by
    rw [← Set.image_comp]
    congr 1
    funext x
    exact (hπ_β x).symm
  rw [himg]
  exact hπ_closed _ hβC_closed

/-- Specialize `keelMori_closedMap_of_groupoid` to `G.realization B hS hU hR hP_st` (matching the
exact opaque-wrapper pattern of `keelMori_quotient_of_realization`). -/
public theorem keelMori_closedMap_of_realization
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}} (hS : B.Contains S)
    (G : Stacks.Groupoids.GroupoidScheme S) [Etale G.source.left] [Etale G.target.left]
    (hU : B.Contains G.objects.left) (hR : B.Contains G.arrows.left)
    (hP_st : B.Contains (pullback G.source G.target).left)
    {C : KeelMoriCover B S hS
      (smallAlgebraicQuotientStack.{u, u} (G.realization B hS hU hR hP_st)
        (Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
          B hS hU hR hP_st))}
    (hC : C.IsSmall)
    (hUH : UniversalHomeomorphism B S hS (KeelMoriCover.moduliMap hC))
    (hu : IsUniformCategoricalModuliSpace B S hS (KeelMoriCover.Msp' hC)
      (KeelMoriCover.moduliMap hC).hom)
    (T_B P_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    (φ₀ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU) ⟶ KeelMoriCover.Mq hC)
    (hφ₀_inv : yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.target) ≫ φ₀ =
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source) ≫ φ₀)
    (hφ₀_init : ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS)
      (ψ : yoneda.obj (Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU) ⟶ W.obj),
      yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.target) ≫ ψ =
        yoneda.map (Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source) ≫ ψ →
      ∃! χ : KeelMoriCover.Mq hC ⟶ W.obj, φ₀ ≫ χ = ψ)
    (g_B : yoneda.obj T_B ⟶ KeelMoriCover.Mq hC)
    (pU_B : P_B ⟶ Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU) (pT_B : P_B ⟶ T_B)
    (hpb : IsPullback (yoneda.map pU_B) (yoneda.map pT_B) φ₀ g_B)
    (C_P : Set ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B))
    (hC_closed : IsClosed C_P)
    (hC_sat : ∀ (K : Type u) [Field K]
      (z₁ z₂ : Spec (.of K) ⟶ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj P_B)
      (r : Spec (.of K) ⟶ G.arrows.left),
      z₁ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B = z₂ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B →
      r ≫ G.target.left = z₁ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pU_B →
      r ≫ G.source.left = z₂ ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pU_B →
      ∀ pt : Spec (.of K), z₁.base pt ∈ C_P ↔ z₂.base pt ∈ C_P) :
    IsClosed (((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B).base '' C_P) := by
  let H := G.realization B hS hU hR hP_st
  let hH := Stacks.Groupoids.GroupoidScheme.isAlgebraicStack_quotientStack_realization.{u, u}
    B hS hU hR hP_st
  let M_B := KeelMoriCover.Msp' hC
  let f_B := KeelMoriCover.moduliMap hC
  let f_q : quotientStack H ⥤ᵇ (fibredCategory B S hS M_B.obj).val :=
    BasedFunctor.comp (smallQuotientStackEquivalence H).inverse f_B.hom.hom
  let φ : H.objects.obj ⟶ M_B.obj := (restrictedMorphism H f_q).hom
  let U_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hU
  let R_B : Stacks.AlgebraicGeometry.BigFppfOver B S hS := Stacks.AlgebraicGeometry.Space.schemeSiteObject B hS hR
  let s_B : R_B ⟶ U_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.source
  let t_B : R_B ⟶ U_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hU G.target
  have ht : H.target.hom = yoneda.map t_B :=
    Stacks.Groupoids.GroupoidScheme.realization_target G B hS hU hR hP_st
  have hs : H.source.hom = yoneda.map s_B :=
    Stacks.Groupoids.GroupoidScheme.realization_source G B hS hU hR hP_st
  obtain ⟨hφ_inv0, hφ_init0⟩ := keelMori_quotient_init_of_groupoid B hS H hH M_B f_B hu
  have hφ_inv : yoneda.map t_B ≫ φ = yoneda.map s_B ≫ φ := by rw [← ht, ← hs]; exact hφ_inv0
  have hφ_init : ∀ (W : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS) (ψ : yoneda.obj U_B ⟶ W.obj),
      yoneda.map t_B ≫ ψ = yoneda.map s_B ≫ ψ → ∃! χ : M_B.obj ⟶ W.obj, φ ≫ χ = ψ :=
    fun W ψ hψ => hφ_init0 W ψ (by rw [ht, hs]; exact hψ)
  obtain ⟨χ₁, hχ₁, _⟩ := hφ₀_init M_B φ hφ_inv
  obtain ⟨χ₂, hχ₂, _⟩ := hφ_init M_B φ₀ hφ₀_inv
  have hχ12 : χ₁ ≫ χ₂ = 𝟙 M_B.obj := by
    have h := (hφ₀_init M_B φ₀ hφ₀_inv).choose_spec.2
    exact (h (χ₁ ≫ χ₂) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hχ₁).trans hχ₂))).trans
      (h (𝟙 _) (Category.comp_id _)).symm
  have hχ21 : χ₂ ≫ χ₁ = 𝟙 M_B.obj := by
    have h := (hφ_init M_B φ hφ_inv).choose_spec.2
    exact (h (χ₂ ≫ χ₁) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hχ₂).trans hχ₁))).trans
      (h (𝟙 _) (Category.comp_id _)).symm
  let e_φ : M_B.obj ≅ M_B.obj := ⟨χ₁, χ₂, hχ12, hχ21⟩
  have hpb' : IsPullback (yoneda.map pU_B) (yoneda.map pT_B) φ (g_B ≫ e_φ.hom) := by
    have h1 : IsPullback (yoneda.map pU_B) (yoneda.map pT_B) (φ₀ ≫ e_φ.hom) (g_B ≫ e_φ.hom) :=
      IsPullback.of_iso hpb (Iso.refl _) (Iso.refl _) (Iso.refl _) e_φ
        (by simp) (by simp) (by simp) (by simp)
    have hφ0_e : φ₀ ≫ e_φ.hom = φ := hχ₁
    rw [hφ0_e] at h1
    exact h1
  have hsEt : Stacks.AlgebraicGeometry.Space.etaleMorphisms B S hS H.source :=
    (Stacks.AlgebraicGeometry.Space.isEtale_yoneda_map_iff B S hS s_B).2 (inferInstanceAs (Etale G.source.left))
  have hsSm : Stacks.AlgebraicGeometry.Space.smoothMorphismProperty B S hS H.source :=
    Stacks.AlgebraicGeometry.Space.isSmooth_of_isEtale B S hS H.objects.property hsEt
  exact keelMori_closedMap_of_groupoid B hS H hH
    (Stacks.Groupoids.GroupoidScheme.isFlat_realization_source B hS hU hR hP_st)
    (Stacks.Groupoids.GroupoidScheme.isFlat_realization_target B hS hU hR hP_st)
    (Stacks.Groupoids.GroupoidScheme.isLocallyOfFinitePresentation_realization_source B hS hU hR hP_st)
    (Stacks.Groupoids.GroupoidScheme.isLocallyOfFinitePresentation_realization_target B hS hU hR hP_st)
    hsSm M_B f_B hUH T_B P_B (g_B ≫ e_φ.hom) (yoneda.map pU_B) pT_B hpb' C_P hC_closed
    (fun K _ V eV z₁_B z₂_B r_inv hzT hr_s hr_t pt => by
      let r_inv' : V ⟶ R_B := r_inv
      have hr_s' : r_inv' ≫ s_B = z₁_B ≫ pU_B := by rw [hs] at hr_s; exact hr_s
      have hr_t' : r_inv' ≫ t_B = z₂_B ≫ pU_B := by rw [ht] at hr_t; exact hr_t
      let inv_B : R_B ⟶ R_B := Stacks.AlgebraicGeometry.Space.schemeSiteMap B hS hR hR G.inverse
      let r_B : V ⟶ R_B := r_inv' ≫ inv_B
      have hr_t_B : r_B ≫ t_B = z₁_B ≫ pU_B := by
        have hinv_t : inv_B ≫ t_B = s_B := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
          change G.inverse.left ≫ G.target.left = G.source.left
          exact congrArg Over.Hom.left G.target_inverse)
        rw [Category.assoc, hinv_t, hr_s']
      have hr_s_B : r_B ≫ s_B = z₂_B ≫ pU_B := by
        have hinv_s : inv_B ≫ s_B = t_B := (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map_injective (by
          change G.inverse.left ≫ G.source.left = G.target.left
          exact congrArg Over.Hom.left G.source_inverse)
        rw [Category.assoc, hinv_s, hr_t']
      let z₁ := eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B
      let z₂ := eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B
      let r := eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r_B
      refine hC_sat K z₁ z₂ r ?_ ?_ ?_ pt
      · change eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B =
          eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pT_B
        rw [← Functor.map_comp, ← Functor.map_comp, hzT]
      · change eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map t_B =
          eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₁_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pU_B
        rw [← Functor.map_comp, ← Functor.map_comp, hr_t_B]
      · change eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map r_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map s_B =
          eV.inv ≫ (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map z₂_B ≫
            (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).map pU_B
        rw [← Functor.map_comp, ← Functor.map_comp, hr_s_B])


end HodgeAtoms.Stack.StacksKeelMoriBridge
