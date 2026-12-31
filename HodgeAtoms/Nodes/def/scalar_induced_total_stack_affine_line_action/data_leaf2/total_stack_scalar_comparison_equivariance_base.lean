module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceApp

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

/-- Both composites in the equivariance modification equation have identity base component. -/
@[blueprint "total_stack_scalar_comparison_equivariance_base"]
theorem totalStackScalarComparison_equivariance_base :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U) (a : (D(P)).obj T),
      ((totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom ≫
        (γ(LQ).app U).toFunctor.map (((Dₑ).naturality f).hom.toNatTrans.app a) ≫
        (γ(LQ).naturality f).hom.toNatTrans.app (((Dₑ).app T).toFunctor.obj a)).base =
          𝟙 (((D(P)).map f).toFunctor.obj a).snd.base ∧
      ((((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a) ≫
        ((Fₑ).naturality f).hom.toNatTrans.app (((γ(LP)).app T).toFunctor.obj a)) ≫
        ((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).base =
          𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := by
  intro T U f a
  have comparisonBase : (totalStackEquivarianceApp LP LQ F K U (((D(P)).map f).toFunctor.obj a)).hom.base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have scalarNaturalityBase : (((Fₑ).app U).toFunctor.map (((γ(LP)).naturality f).hom.toNatTrans.app a)).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := rfl
  have restrictedComparisonBase : (((totalStack Q).map f).toFunctor.map
      (totalStackEquivarianceApp LP LQ F K T a).hom).base =
      𝟙 (((D(P)).map f).toFunctor.obj a).snd.base := by
    rw [show (((totalStack Q).map f).toFunctor.map (totalStackEquivarianceApp LP LQ F K T a).hom).base =
        (X.map f).toFunctor.map ((totalStackEquivarianceApp LP LQ F K T a).hom.base) from rfl,
      show (totalStackEquivarianceApp LP LQ F K T a).hom.base = 𝟙 a.snd.base from rfl]
    exact (X.map f).toFunctor.map_id _
  constructor
  · erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    erw [comparisonBase, Category.id_comp, Category.id_comp]
  · erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base,
      Pseudofunctor.CoGrothendieck.categoryStruct_comp_base]
    erw [scalarNaturalityBase, restrictedComparisonBase, Category.id_comp, Category.id_comp]

end HodgeAtoms.Stack
