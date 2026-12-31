module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_fibre_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_equivariance_modification
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_zero_modification
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceIso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackZeroComparisonIso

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

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L
local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

variable (K : PicardStackScalarCompatibility LP LQ F)

set_option backward.isDefEq.respectTransparency false in
/-- The vertical scalar and Picard-unit comparisons are natural on test fibres
and satisfy the modification equations for restriction. -/
@[blueprint "total_stack_scalar_comparison_naturality"]
theorem totalStackComparisons_natural :
    ∃ h : TotalStackComparisonNaturality LP LQ F K,
    (∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U),
      (D(P)).map f ◁ (totalStackEquivarianceIso LP LQ F K h U).hom ≫ ((Dₑ ≫ γ(LQ)).naturality f).hom =
        ((γ(LP) ≫ Fₑ).naturality f).hom ≫
          (totalStackEquivarianceIso LP LQ F K h T).hom ▷ (totalStack Q).map f) ∧
    (∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U),
      X.map f ◁ (totalStackZeroComparisonIso LP LQ F K h U).hom ≫ ((z(LQ)).naturality f).hom =
        ((z(LP) ≫ Fₑ).naturality f).hom ≫
          (totalStackZeroComparisonIso LP LQ F K h T).hom ▷ (totalStack Q).map f) := by
  let h := totalStackScalarComparison_fibre_naturality LP LQ F K
  refine ⟨h, ?_, ?_⟩
  · exact totalStackScalarComparison_equivariance_modification LP LQ F K h
  · exact totalStackScalarComparison_zero_modification LP LQ F K h

set_option backward.isDefEq.respectTransparency false in
def totalStackEquivariance : γ(LP) ≫ Fₑ ≅ Dₑ ≫ γ(LQ) :=
  let h := totalStackComparisons_natural LP LQ F K
  Pseudofunctor.StrongTrans.isoMk (totalStackEquivarianceIso LP LQ F K h.choose)
    h.choose_spec.1

set_option backward.isDefEq.respectTransparency false in
/-- The zero-section comparison whose forward components project to identities in `X`. -/
def totalStackZeroComparison :
    { ζ : z(LP) ≫ Fₑ ≅ z(LQ) // ∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
      ((totalStackProj Q).app T).toFunctor.map ((ζ.hom.as.app T).toNatTrans.app x) = 𝟙 x } := by
  let h := totalStackComparisons_natural LP LQ F K
  refine ⟨Pseudofunctor.StrongTrans.isoMk
    (totalStackZeroComparisonIso LP LQ F K h.choose) h.choose_spec.2, ?_⟩
  intro T x
  rfl

end HodgeAtoms.Stack
