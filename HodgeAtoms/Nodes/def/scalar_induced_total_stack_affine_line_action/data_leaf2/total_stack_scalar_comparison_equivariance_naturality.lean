module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackEquivarianceApp
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality_fibre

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

/-- On the scalar action domain of each test object, the scalar equivariance comparison built
from `K` is natural. -/
@[blueprint "total_stack_scalar_comparison_equivariance_naturality"]
theorem totalStackScalarComparison_equivariance_naturality :
    ∀ (T : LocallyDiscrete Cᵒᵖ) {a b : (D(P)).obj T} (k : a ⟶ b),
      (((γ(LP)) ≫ Fₑ).app T).toFunctor.map k ≫ (totalStackEquivarianceApp LP LQ F K T b).hom =
        (totalStackEquivarianceApp LP LQ F K T a).hom ≫ ((Dₑ ≫ γ(LQ)).app T).toFunctor.map k := by
  intro T a b k
  have hb := totalStackScalarComparison_naturality_base LP LQ F K T k
  have hbEq := hb.1.trans hb.2.symm
  exact Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbEq
    (totalStackScalarComparison_naturality_fibre LP LQ F K T k hbEq)

end HodgeAtoms.Stack
