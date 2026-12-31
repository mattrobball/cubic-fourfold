module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_additive_morphism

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

set_option backward.isDefEq.respectTransparency false in
/-- For Picard stacks linear over the pullback of `R` to the contravariant
Grothendieck category of `X`, this compares the image of the source zero
section under the induced total-stack map with the target zero section at
`x : X(T)`. It is the image under the target fibre inclusion of the inverse
monoidal unit comparison of `F` at the object over `(T, x)`. -/
def totalStackZeroComparisonApp (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T) :
    ((scalarZeroSection LP ≫ totalStackMorphism F.toStrongTrans).app T).toFunctor.obj x ≅
      ((scalarZeroSection LQ).app T).toFunctor.obj x :=
  letI := LP.monoidal ((ι X T.as.unop).obj x)
  letI := LQ.monoidal ((ι X T.as.unop).obj x)
  letI := LP.symmetric ((ι X T.as.unop).obj x)
  letI := LQ.symmetric ((ι X T.as.unop).obj x)
  letI := F.braided ⟨op ((ι X T.as.unop).obj x)⟩
  (ι ((ι X T.as.unop).op.toPseudofunctor.comp Q) x).mapIso
    (Functor.Monoidal.εIso (F.toStrongTrans.app ⟨op ((ι X T.as.unop).obj x)⟩).toFunctor).symm

end ZeroComparison


set_option quotPrecheck false








end HodgeAtoms.Stack
