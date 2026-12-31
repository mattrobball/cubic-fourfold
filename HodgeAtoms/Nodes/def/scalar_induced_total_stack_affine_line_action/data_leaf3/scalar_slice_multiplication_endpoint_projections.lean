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
local notation "pE" => map (totalStackProj P)
local notation "pD" => map prE ⋙ pE
local notation "pD₂" => map prD ⋙ pD

local notation "fOne" => (𝟙 E : E ⟶ E)
local notation "gOne" => scalarSection true ≫ γ
local notation "fZero" => scalarSection false ≫ γ
local notation "gZero" => totalStackProj P ≫ scalarZeroSection L
local notation "m" => scalarMultiply
local notation "i" => scalarIterate γ

set_option backward.isDefEq.respectTransparency false in
/-- For the total categories `D` of scalar multiplication, `D₂` of iterated scalar input,
and `E` of `P`, the three assumed projection identities imply the corresponding identities
for the two endpoint composites. Here `pD`, `pD₂`, and `pE` are the induced total projections,
`m` is scalar multiplication, `i` is scalar iteration by `γ`, and `γ` is the native action. -/
@[blueprint "scalar_slice_multiplication_endpoint_projections"]
theorem scalarSliceMultiplicationEndpointProjections
    (hMultiply : map m ⋙ pD = pD₂)
    (hIterate : map i ⋙ pD = pD₂)
    (hAction : map γ ⋙ pE = pD) :
    (map (m ≫ γ) ⋙ pE = pD₂) ∧ (map (i ≫ γ) ⋙ pE = pD₂) := by
  constructor
  · rw [map_comp_eq]
    calc
      map m ⋙ map γ ⋙ pE = map m ⋙ (map γ ⋙ pE) := rfl
      _ = map m ⋙ pD := by rw [hAction]
      _ = pD₂ := hMultiply
  · rw [map_comp_eq]
    calc
      map i ⋙ map γ ⋙ pE = map i ⋙ (map γ ⋙ pE) := rfl
      _ = map i ⋙ pD := by rw [hAction]
      _ = pD₂ := hIterate

end HodgeAtoms.Stack
