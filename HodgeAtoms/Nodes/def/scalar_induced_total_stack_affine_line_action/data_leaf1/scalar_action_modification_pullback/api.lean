module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp

public section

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

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P

set_option backward.isDefEq.respectTransparency false in
/-- The unit modification includes the inverse unit comparison into the total fibre. -/
theorem nativeScalarOne_hom_app (T : LocallyDiscrete Cᵒᵖ) (e : (E).obj T) :
    ((nativeScalarOne L).hom.as.app T).toNatTrans.app e =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
        ((L.scalarOne ((ι X T.as.unop).obj e.base)).inv.app e.fiber) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The zero modification includes the zero comparison into the total fibre. -/
theorem nativeScalarZero_hom_app (T : LocallyDiscrete Cᵒᵖ) (e : (E).obj T) :
    ((nativeScalarZero L).hom.as.app T).toNatTrans.app e =
      letI := L.monoidal
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.base).map
        ((L.scalarZero ((ι X T.as.unop).obj e.base)).hom.app e.fiber) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The multiplication modification includes the multiplication comparison into the total fibre. -/
theorem nativeScalarMul_hom_app (T : LocallyDiscrete Cᵒᵖ) (e : (D₂).obj T) :
    ((nativeScalarMul L).hom.as.app T).toNatTrans.app e =
      (ι ((ι X T.as.unop).op.toPseudofunctor.comp P) e.snd.snd.base).map
        ((L.scalarMul ((ι X T.as.unop).obj e.snd.snd.base) e.fst.1.as e.snd.fst.1.as).hom.app
          e.snd.snd.fiber) := by
  rfl

end HodgeAtoms.Stack
