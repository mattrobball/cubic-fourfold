module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarAction_coherence

@[expose] public noncomputable section

open CategoryTheory

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})
variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ P)

/-- The native affine-line action, its invertible unit, zero and multiplication
modifications, their coherence, and their restrictions to slices. For a scalar-compatible
Picard stack morphism the package supplies its total-stack strong transformation together
with the equivariance and zero-section modifications and the comparison laws. -/
@[blueprint "def.scalar_induced_total_stack_affine_line_action"]
noncomputable def scalarInducedTotalStackAffineLineAction :=
  (nativeScalarAction L,
    (nativeScalarOne L, nativeScalarZero L, nativeScalarMul L),
    (PLift.up (private_decl% (nativeScalarAction_over L)), PLift.up (private_decl% (scalarAction_coherence L))),
    (fun {Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
      (LQ : StructureSheafLinearPicardStack J
        ⟨(Pseudofunctor.CoGrothendieck.forget X).op ⋙ R, hR⟩ Q)
      (F : PicardStackMorphism P Q
        (fun c => L.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => L.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => L.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))
      (K : PicardStackScalarCompatibility L LQ F) =>
      (totalStackMorphism F.toStrongTrans, totalStackScalarFunctoriality L LQ F K)),
    nativeScalarSliceAction L)

end HodgeAtoms.Stack
