module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares_public.TotalStackScalarComparisonLaws
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_equivalence_public.IsTotalStackScalarEquivalence

public noncomputable section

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

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L

local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

variable (K : PicardStackScalarCompatibility LP LQ F)

set_option backward.isDefEq.respectTransparency false in
/-- Totalization of a scalar-compatible additive morphism. The underlying transformation
is `totalStackMorphism F.toStrongTrans`, and the two isomorphisms are the induced
equivariance and zero-section modifications. -/
@[blueprint "def.scalar_induced_total_stack_affine_line_action.data_leaf2"]
def totalStackScalarFunctoriality :
    { comparisons : (γ(LP) ≫ Fₑ ≅ Dₑ ≫ γ(LQ)) × (z(LP) ≫ Fₑ ≅ z(LQ)) //
      Fₑ ≫ totalStackProj Q = totalStackProj P ∧
      TotalStackScalarComparisonLaws LP LQ F comparisons.1 comparisons.2 ∧
      ((∀ c : X.CoGrothendieck, F₀(c).IsEquivalence) →
        IsTotalStackScalarEquivalence LP LQ F K comparisons.1 comparisons.2) } :=
  ⟨⟨totalStackEquivariance LP LQ F K, (totalStackZeroComparison LP LQ F K).val⟩,
    (scalarDomainMorphism_laws (R := R) F.toStrongTrans).1, totalStackScalarComparison_laws LP LQ F K,
    totalStackScalarEquivalence_of_fibreEquivalences LP LQ F K⟩

end HodgeAtoms.Stack
