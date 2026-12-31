module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.TotalStackComparisonNaturality
public import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_j_hom_laws
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_app_lift
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_equivariance_j_fiber

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open _root_.CategoryTheory.Pseudofunctor.CoGrothendieck (ι forget cartesianLift)
open _root_.Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck (forgetComp)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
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
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

set_option backward.isDefEq.respectTransparency false in
/-- The equivariance equation transported to the total Grothendieck
category of `Q` over the site: the image of the equivariance comparison
at the restricted point followed by the scalar action on the site applied
to the composite of the domain-map comparison and a cartesian lift equals
the total morphism applied to the scalar action on the site applied to a
cartesian lift, followed by the image of the equivariance comparison. -/
@[blueprint "total_stack_scalar_comparison_equivariance_j_goal"]
theorem totalStackScalarComparison_equivariance_j_goal :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (D(P)).obj T),
      (forgetComp Q (ι X U.as.unop)).map (totalStackEquivarianceApp LP LQ F K U
          (((D(P)).map f).toFunctor.obj a)).hom ≫
        (Pseudofunctor.CoGrothendieck.map
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
          ((forgetComp (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q) (ι X U.as.unop)).map
              (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
              (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                f.as.unop)) =
      (Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
          ((Pseudofunctor.CoGrothendieck.map
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP)).map
            (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
              (scalarActionDomainObj T.as.unop a).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop a).base f.as.unop))) ≫
        (forgetComp Q (ι X T.as.unop)).map (totalStackEquivarianceApp LP LQ F K T a).hom := by
  intro T U f a
  have hDeSnd : (((Dₑ).naturality f).hom.toNatTrans.app a).snd =
      (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop a.snd).hom := rfl
  have hDeFst : (((Dₑ).naturality f).hom.toNatTrans.app a).fst = 𝟙 _ := rfl
  have hCoBase : ∀ {F' G' : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
      (β : F' ⟶ G') {x y : F'.CoGrothendieck} (q : x ⟶ y),
      ((Pseudofunctor.CoGrothendieck.map β).map q).base = q.base := by intros; rfl
  have hCoFiber : ∀ {F' G' : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
      (β : F' ⟶ G') {x y : F'.CoGrothendieck} (q : x ⟶ y),
      ((Pseudofunctor.CoGrothendieck.map β).map q).fiber =
        (β.app ⟨op x.base⟩).toFunctor.map q.fiber ≫
          (β.naturality q.base.op.toLoc).hom.toNatTrans.app y.fiber := by intros; rfl
  have hb : ((forgetComp Q (ι X U.as.unop)).map (totalStackEquivarianceApp LP LQ F K U
          (((D(P)).map f).toFunctor.obj a)).hom ≫
        (Pseudofunctor.CoGrothendieck.map
          (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LQ)).map
          ((forgetComp (scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q) (ι X U.as.unop)).map
              (scalarActionDomainMap U.as.unop (((Dₑ).naturality f).hom.toNatTrans.app a)) ≫
            cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
              (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
                f.as.unop))).base =
        ((Pseudofunctor.CoGrothendieck.map F.toStrongTrans).map
          ((Pseudofunctor.CoGrothendieck.map
            (scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} LP)).map
            (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
              (scalarActionDomainObj T.as.unop a).fiber
              (cartesianLift (F := X)
                (scalarActionDomainObj T.as.unop a).base f.as.unop))) ≫
        (forgetComp Q (ι X T.as.unop)).map (totalStackEquivarianceApp LP LQ F K T a).hom).base := by
    have hιidU : (ι X U.as.unop).map (𝟙 (((D(P)).map f).toFunctor.obj a).snd.base) =
        𝟙 _ := (ι X U.as.unop).map_id _
    have hιidT : (ι X T.as.unop).map (𝟙 a.snd.base) =
        𝟙 _ := (ι X T.as.unop).map_id _
    have hDomMapBase : (scalarActionDomainMap U.as.unop
          (((Dₑ).naturality f).hom.toNatTrans.app a)).base =
        𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
    have hDomBaseι : (ι X U.as.unop).map (scalarActionDomainMap U.as.unop
          (((Dₑ).naturality f).hom.toNatTrans.app a)).base =
        𝟙 _ := by rw [hDomMapBase]; exact (ι X U.as.unop).map_id _
    have hCBQ : (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) Q)
        (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).fiber
        (cartesianLift (F := X)
          (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
          f.as.unop)).base =
      cartesianLift (F := X)
        (scalarActionDomainObj T.as.unop (((Dₑ).app T).toFunctor.obj a)).base
        f.as.unop := rfl
    have hCBP : (cartesianLift (F := scalarProdPseudofunctor ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R) P)
        (scalarActionDomainObj T.as.unop a).fiber
        (cartesianLift (F := X)
          (scalarActionDomainObj T.as.unop a).base f.as.unop)).base =
      cartesianLift (F := X)
        (scalarActionDomainObj T.as.unop a).base f.as.unop := rfl
    simp only [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, totalStackJHom_base, hCoBase,
      totalStackEquivarianceApp, Functor.mapIso_hom,
      Pseudofunctor.CoGrothendieck.ι_map_base, hιidU, hιidT, hDomBaseι, hCBQ, hCBP]
    erw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
      CategoryTheory.Category.comp_id]
    rfl
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb (totalStackScalarComparison_equivariance_j_fiber LP LQ F K f a hb)
end HodgeAtoms.Stack
