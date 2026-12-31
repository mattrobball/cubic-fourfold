module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action_fibre
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_domain_arrow
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site_public.scalarActionOnSite
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_on_site_public.scalarActionRestriction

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
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc}
  (scalarProdSnd R X) (totalStackProj P)

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarAction_map (T : LocallyDiscrete Cᵒᵖ) {a b : (D).obj T}
    (k : a ⟶ b)
    (h : a.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.base).op b.fst.1.as) :
    ((nativeScalarAction L).app T).toFunctor.map k =
      let f := (ι X T.as.unop).map k.snd.base
      let c := (ι X T.as.unop).obj a.snd.base
      Pseudofunctor.CoGrothendieck.Hom.mk (F := (ι X T.as.unop).op.toPseudofunctor.comp P)
        (X := ((nativeScalarAction L).app T).toFunctor.obj a)
        (Y := ((nativeScalarAction L).app T).toFunctor.obj b) k.snd.base
        (((L.scalar c a.fst.1.as).map k.snd.fiber ≫
            eqToHom (congrArg
              (fun r => (L.scalar c r).obj ((P.map f.op.toLoc).toFunctor.obj b.snd.fiber)) h)) ≫
          (L.scalarRestriction f b.fst.1.as).inv.app b.snd.fiber) := by
  rfl

end HodgeAtoms.Stack
