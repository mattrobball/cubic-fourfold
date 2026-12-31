module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceApp

@[expose] public noncomputable section

open CategoryTheory Opposite Bicategory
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
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

/-- The base components of the two sides of the scalar equivariance naturality
equation agree: both are the base of `k.snd`. -/
@[blueprint "total_stack_scalar_comparison_naturality_base"]
theorem totalStackScalarComparison_naturality_base :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b),
      ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫
        (totalStackEquivarianceApp LP LQ F K T b).hom).base = k.snd.base ∧
      ((totalStackEquivarianceApp LP LQ F K T a).hom ≫
        ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k).base = k.snd.base := by
  intro T a b k
  have bL : ((((γ(LP)) ≫ Fₑ).app T).toFunctor.map k).base = k.snd.base := rfl
  have bR : (((Dₑ ≫ γ(LQ)).app T).toFunctor.map k).base = k.snd.base := rfl
  have bEa : (totalStackEquivarianceApp LP LQ F K T a).hom.base = 𝟙 a.snd.base := rfl
  have bEb : (totalStackEquivarianceApp LP LQ F K T b).hom.base = 𝟙 b.snd.base := rfl
  constructor
  · erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, bL, bEb]
    exact CategoryTheory.Category.comp_id _
  · erw [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, bEa, bR]
    exact CategoryTheory.Category.id_comp _

end HodgeAtoms.Stack
