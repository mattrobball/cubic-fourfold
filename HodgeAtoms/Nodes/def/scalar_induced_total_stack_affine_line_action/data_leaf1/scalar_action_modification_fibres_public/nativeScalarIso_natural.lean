module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarMulIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarOneIsoApp
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_fibres_public.nativeScalarZeroIsoApp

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

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)
set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "oneAction" => scalarSection true ≫ γ
local notation "zeroAction" => scalarSection false ≫ γ
local notation "zeroProjection" => totalStackProj P ≫ scalarZeroSection L
local notation "productAction" => scalarMultiply ≫ γ
local notation "iteratedAction" => scalarIterate (nativeScalarAction L) ≫ γ







set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_modification_fibres"]
theorem nativeScalarIso_natural :
    (∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T} (k : e ⟶ e'), (((𝟙 E : E ⟶ E)).app T).toFunctor.map k ≫ (nativeScalarOneIsoApp L T e').hom =
      (nativeScalarOneIsoApp L T e).hom ≫ ((oneAction).app T).toFunctor.map k) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (E).obj T} (k : e ⟶ e'), ((zeroAction).app T).toFunctor.map k ≫ (nativeScalarZeroIsoApp L T e').hom =
      (nativeScalarZeroIsoApp L T e).hom ≫ ((zeroProjection).app T).toFunctor.map k) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) {e e' : (D₂).obj T} (k : e ⟶ e'), ((productAction).app T).toFunctor.map k ≫ (nativeScalarMulIsoApp L T e').hom =
      (nativeScalarMulIsoApp L T e).hom ≫ ((iteratedAction).app T).toFunctor.map k) := by
  exact ⟨nativeScalarOneComponent_natural L,
    ⟨nativeScalarZeroComponent_natural L, nativeScalarMulComponent_natural L⟩⟩

end HodgeAtoms.Stack
