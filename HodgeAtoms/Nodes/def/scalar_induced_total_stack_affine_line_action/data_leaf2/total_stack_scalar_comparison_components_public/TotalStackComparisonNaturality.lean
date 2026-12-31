module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceApp

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}

section ZeroComparison

variable {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))


end ZeroComparison

variable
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
/-- In the setup of a ring presheaf `R` on `C` and a category-valued
pseudofunctor `X` on `Cᵒᵖ`, `LP` and `LQ` are linear Picard stacks on the
contravariant Grothendieck category of `X`, linear over the pullback of `R`.
For the totalizations over `X`, this predicate says that the scalar
equivariance components induced by `K` and the zero-section components induced by
the inverse monoidal unit comparison of `F` are natural on each test fibre. -/
def TotalStackComparisonNaturality : Prop :=
    (∀ (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b),
      (((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫ (totalStackEquivarianceApp LP LQ F K T b).hom =
        (totalStackEquivarianceApp LP LQ F K T a).hom ≫ ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) {x y : X.obj T} (k : x ⟶ y),
      (((z(LP)) ≫ Fₑ).app T).toFunctor.map k ≫ (totalStackZeroComparisonApp LP LQ F T y).hom =
        (totalStackZeroComparisonApp LP LQ F T x).hom ≫ ((z(LQ)).app T).toFunctor.map k)



end HodgeAtoms.Stack
