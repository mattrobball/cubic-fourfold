module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_equivariance_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_equivariance_fibre
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceIso

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
  (K : PicardStackScalarCompatibility LP LQ F)

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

/-- The scalar equivariance comparison satisfies its restriction modification equation. -/
@[blueprint "total_stack_scalar_comparison_equivariance_modification"]
theorem totalStackScalarComparison_equivariance_modification
    (h : TotalStackComparisonNaturality LP LQ F K) :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U),
      (D(P)).map f ◁ (totalStackEquivarianceIso LP LQ F K h U).hom ≫
          ((Dₑ ≫ γ(LQ)).naturality f).hom =
        ((γ(LP) ≫ Fₑ).naturality f).hom ≫
          (totalStackEquivarianceIso LP LQ F K h T).hom ▷ (totalStack Q).map f := by
  intro T U f
  apply Cat.Hom₂.ext
  apply NatTrans.ext'
  funext a
  rw [CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.Cat.Hom.toNatTrans_comp]
  simp only [CategoryTheory.NatTrans.vcomp_app']
  rw [CategoryTheory.Cat.whiskerLeft_toNatTrans, CategoryTheory.Cat.whiskerRight_toNatTrans]
  rw [Functor.whiskerLeft_app, Functor.whiskerRight_app]
  change (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        ((scalarDomainMorphism F.toStrongTrans ≫ γ(LQ)).naturality f).hom.toNatTrans.app a =
      ((γ(LP) ≫ totalStackMorphism F.toStrongTrans).naturality f).hom.toNatTrans.app a ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom
  have natLQ : ((Dₑ ≫ γ(LQ)).naturality f).hom =
      (α_ ((D(P)).map f) ((Dₑ).app U) ((γ(LQ)).app U)).inv ≫
      ((Dₑ).naturality f).hom ▷ ((γ(LQ)).app U) ≫
      (α_ ((Dₑ).app T) ((D(Q)).map f) ((γ(LQ)).app U)).hom ≫
      ((Dₑ).app T) ◁ ((γ(LQ)).naturality f).hom ≫
      (α_ ((Dₑ).app T) ((γ(LQ)).app T) ((totalStack Q).map f)).inv := by
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.comp_app]
    cat_disch
  have natF : ((γ(LP) ≫ Fₑ).naturality f).hom =
      (α_ ((D(P)).map f) ((γ(LP)).app U) ((Fₑ).app U)).inv ≫
      ((γ(LP)).naturality f).hom ▷ ((Fₑ).app U) ≫
      (α_ ((γ(LP)).app T) ((totalStack P).map f) ((Fₑ).app U)).hom ≫
      ((γ(LP)).app T) ◁ ((Fₑ).naturality f).hom ≫
      (α_ ((γ(LP)).app T) ((Fₑ).app T) ((totalStack Q).map f)).inv := by
    simp only [CategoryTheory.Pseudofunctor.StrongTrans.comp_app]
    cat_disch
  rw [natLQ, natF]
  simp only [CategoryTheory.Cat.Hom.toNatTrans_comp, CategoryTheory.NatTrans.vcomp_app',
    CategoryTheory.Cat.whiskerLeft_toNatTrans, CategoryTheory.Cat.whiskerRight_toNatTrans,
    Functor.whiskerLeft_app, Functor.whiskerRight_app]
  rw [show (α_ ((D(P)).map f) ((Dₑ).app U) ((γ(LQ)).app U)).inv.toNatTrans.app a = 𝟙 (((γ(LQ)).app U).toFunctor.obj (((Dₑ).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a))) from rfl]
  rw [show (α_ ((Dₑ).app T) ((D(Q)).map f) ((γ(LQ)).app U)).hom.toNatTrans.app a = 𝟙 (((γ(LQ)).app U).toFunctor.obj (((D(Q)).map f).toFunctor.obj (((Dₑ).app T).toFunctor.obj a))) from rfl]
  rw [show (α_ ((Dₑ).app T) ((γ(LQ)).app T) ((totalStack Q).map f)).inv.toNatTrans.app a = 𝟙 (((totalStack Q).map f).toFunctor.obj (((γ(LQ)).app T).toFunctor.obj (((Dₑ).app T).toFunctor.obj a))) from rfl]
  rw [show (α_ ((D(P)).map f) ((γ(LP)).app U) ((Fₑ).app U)).inv.toNatTrans.app a = 𝟙 (((Fₑ).app U).toFunctor.obj (((γ(LP)).app U).toFunctor.obj (((D(P)).map f).toFunctor.obj a))) from rfl]
  rw [show (α_ ((γ(LP)).app T) ((totalStack P).map f) ((Fₑ).app U)).hom.toNatTrans.app a = 𝟙 (((Fₑ).app U).toFunctor.obj (((totalStack P).map f).toFunctor.obj (((γ(LP)).app T).toFunctor.obj a))) from rfl]
  rw [show (α_ ((γ(LP)).app T) ((Fₑ).app T) ((totalStack Q).map f)).inv.toNatTrans.app a = 𝟙 (((totalStack Q).map f).toFunctor.obj (((Fₑ).app T).toFunctor.obj (((γ(LP)).app T).toFunctor.obj a))) from rfl]
  repeat erw [CategoryTheory.Category.id_comp]
  repeat erw [CategoryTheory.Category.comp_id]
  obtain ⟨hLeft, hRight⟩ := totalStackScalarComparison_equivariance_base LP LQ F K f a
  have hb := hLeft.trans hRight.symm
  apply Pseudofunctor.CoGrothendieck.Hom.ext
  · exact totalStackScalarComparison_equivariance_fibre LP LQ F K h f a hb
  · exact hb

end HodgeAtoms.Stack
