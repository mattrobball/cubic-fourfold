module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.TotalStackComparisonNaturality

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


local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "z(" L ")" => scalarZeroSection L

variable (K : PicardStackScalarCompatibility LP LQ F)




set_option backward.isDefEq.respectTransparency false in
/-- For each locally discrete test object, the zero-section comparison is the natural
 isomorphism whose component at `x` is the Grothendieck inclusion of the inverse monoidal
 unit comparison of `F` in the fibre over `x`. -/
def totalStackZeroComparisonIso (h : TotalStackComparisonNaturality LP LQ F K)
    (T : LocallyDiscrete Cᵒᵖ) :
    (z(LP) ≫ Fₑ).app T ≅ (z(LQ)).app T :=
  Cat.Hom.isoMk (NatIso.ofComponents (totalStackZeroComparisonApp LP LQ F T)
    (h.2 T))

end HodgeAtoms.Stack
