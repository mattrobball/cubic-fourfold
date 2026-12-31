module

public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift
import all HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift_components
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action.api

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
local notation "γ" => nativeScalarAction L
local notation "productAction" => scalarMultiply ≫ γ
local notation "iteratedAction" => scalarIterate (nativeScalarAction L) ≫ γ

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarSectionAction_map (b : Bool) (T : LocallyDiscrete Cᵒᵖ)
    {e e' : (E).obj T} (k : e ⟶ e')
    (h : (if b then 1 else 0 : R.obj T.as) =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.base).op (if b then 1 else 0)) :
    ((scalarSection b ≫ γ).app T).toFunctor.map k =
      let r : R.obj T.as := if b then 1 else 0
      let f := (ι X T.as.unop).map k.base
      let c := (ι X T.as.unop).obj e.base
      Pseudofunctor.CoGrothendieck.Hom.mk (F := (ι X T.as.unop).op.toPseudofunctor.comp P)
        (X := ((scalarSection b ≫ γ).app T).toFunctor.obj e)
        (Y := ((scalarSection b ≫ γ).app T).toFunctor.obj e') k.base
        (((L.scalar c r).map k.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar c s).obj ((P.map f.op.toLoc).toFunctor.obj e'.fiber)) h)) ≫
          (L.scalarRestriction f r).inv.app e'.fiber) := by
  exact nativeScalarAction_map L T
    (((scalarSection (R := R) (P := P) b).app T).toFunctor.map k) h

set_option backward.isDefEq.respectTransparency false in
theorem nativeScalarMultiplyAction_map (T : LocallyDiscrete Cᵒᵖ)
    {a a' : (D₂).obj T} (k : a ⟶ a')
    (h : a.fst.1.as * a.snd.fst.1.as =
      ((forget X).op ⋙ R).map ((ι X T.as.unop).map k.snd.snd.base).op
        (a'.fst.1.as * a'.snd.fst.1.as)) :
    ((productAction).app T).toFunctor.map k =
      let f := (ι X T.as.unop).map k.snd.snd.base
      let c := (ι X T.as.unop).obj a.snd.snd.base
      Pseudofunctor.CoGrothendieck.Hom.mk (F := (ι X T.as.unop).op.toPseudofunctor.comp P)
        (X := ((productAction).app T).toFunctor.obj a)
        (Y := ((productAction).app T).toFunctor.obj a') k.snd.snd.base
        (((L.scalar c (a.fst.1.as * a.snd.fst.1.as)).map k.snd.snd.fiber ≫
          eqToHom (congrArg
            (fun s => (L.scalar c s).obj ((P.map f.op.toLoc).toFunctor.obj a'.snd.snd.fiber)) h)) ≫
          (L.scalarRestriction f (a'.fst.1.as * a'.snd.fst.1.as)).inv.app a'.snd.snd.fiber) := by
  exact nativeScalarAction_map L T
    (((scalarMultiply (R := R) (P := P)).app T).toFunctor.map k) h

end HodgeAtoms.Stack
