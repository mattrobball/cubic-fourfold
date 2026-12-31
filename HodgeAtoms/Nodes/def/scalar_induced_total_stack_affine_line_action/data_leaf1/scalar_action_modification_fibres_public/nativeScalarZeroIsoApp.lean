module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action

@[expose] public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

universe vc uc w

namespace HodgeAtoms.Stack

variable {C : Type uc} [Category.{vc} C]
  (R : Cᵒᵖ ⥤ CommRingCat.{w})
  (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1})

variable {R X}
  {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)


local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "zeroAction" => scalarSection false ≫ γ
local notation "zeroProjection" => totalStackProj P ≫ scalarZeroSection L


set_option backward.isDefEq.respectTransparency false in
def nativeScalarZeroIsoApp (T : LocallyDiscrete Cᵒᵖ) (e : (E).obj T) :
    ((zeroAction).app T).toFunctor.obj e ≅ ((zeroProjection).app T).toFunctor.obj e :=
  letI := L.monoidal
  (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).mapIso
    ((L.scalarZero ((ι X T.as.unop).obj e.base)).app e.fiber)






end HodgeAtoms.Stack
