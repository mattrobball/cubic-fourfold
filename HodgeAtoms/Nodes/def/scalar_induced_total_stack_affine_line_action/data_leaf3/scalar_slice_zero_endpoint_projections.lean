module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
import Mathlib.CategoryTheory.Bicategory.Grothendieck

public noncomputable section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift forget map map_comp_eq)

namespace HodgeAtoms.Stack

universe w vc uc

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)

set_option quotPrecheck false

local notation "O" => (forget X).op ⋙ R
local notation "S" => scalarProdPseudofunctor O P

set_option hygiene false in
local notation "D" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "prE" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
local notation "D₂" => TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "πE" => map (totalStackProj P)
local notation "πD" => map prE ⋙ πE
local notation "πD₂" => map prD ⋙ πD

local notation "fOne" => (𝟙 E : E ⟶ E)
local notation "gOne" => scalarSection true ≫ γ
local notation "fZero" => scalarSection false ≫ γ
local notation "gZero" => totalStackProj P ≫ scalarZeroSection L
local notation "fMul" => scalarMultiply ≫ γ
local notation "gMul" => scalarIterate γ ≫ γ

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_zero_endpoint_projections"]
theorem scalarSliceZeroEndpointProjections
    (hSection : map (scalarSection false) ⋙ πD = πE)
    (hAction : map γ ⋙ πE = πD)
    (hZeroRetraction : map (scalarZeroSection L ≫ totalStackProj P) = map (𝟙 X : X ⟶ X)) :
    (map fZero ⋙ πE = πE) ∧ (map gZero ⋙ πE = πE) := by
  constructor
  · rw [map_comp_eq]
    calc
      map (scalarSection false) ⋙ map γ ⋙ πE = map (scalarSection false) ⋙ (map γ ⋙ πE) := rfl
      _ = map (scalarSection false) ⋙ πD := by rw [hAction]
      _ = πE := hSection
  · rw [map_comp_eq]
    calc
      map (totalStackProj P) ⋙ map (scalarZeroSection L) ⋙ πE
          = map (totalStackProj P) ⋙ (map (scalarZeroSection L) ⋙ πE) := rfl
      _ = map (totalStackProj P) ⋙ map (scalarZeroSection L ≫ totalStackProj P) := by
            rw [map_comp_eq]
      _ = map (totalStackProj P) ⋙ map (𝟙 X : X ⟶ X) := by rw [hZeroRetraction]
      _ = map (totalStackProj P) := by
            rw [Pseudofunctor.CoGrothendieck.map_id_eq, Functor.comp_id]
      _ = πE := rfl

end HodgeAtoms.Stack
