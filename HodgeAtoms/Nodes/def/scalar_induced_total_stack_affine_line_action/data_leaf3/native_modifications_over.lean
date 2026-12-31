module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modification_endpoints
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modifications_over.unit_zero_projection
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modifications_over.multiplication_projection

@[expose] public noncomputable section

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

variable (q : X.CoGrothendieck)

local notation "fOne" => (𝟙 E : E ⟶ E)
local notation "gOne" => scalarSection true ≫ γ
local notation "fZero" => scalarSection false ≫ γ
local notation "gZero" => totalStackProj P ≫ scalarZeroSection L
local notation "fMul" => scalarMultiply ≫ γ
local notation "gMul" => scalarIterate γ ≫ γ

local notation "a₁" => (nativeScalarSliceEndpoints_over L).1
local notation "b₁" => (nativeScalarSliceEndpoints_over L).2.1
local notation "a₀" => (nativeScalarSliceEndpoints_over L).2.2.1
local notation "b₀" => (nativeScalarSliceEndpoints_over L).2.2.2.1
local notation "aₘ" => (nativeScalarSliceEndpoints_over L).2.2.2.2.1
local notation "bₘ" => (nativeScalarSliceEndpoints_over L).2.2.2.2.2
local notation "σ₁" => nativeScalarOne L
local notation "σ₀" => nativeScalarZero L
local notation "σₘ" => nativeScalarMul L

local notation "f₁q" => CostructuredArrow.map₂ (F := map fOne) (G := 𝟭 _)
  (eqToHom (Eq.trans a₁ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "g₁q" => CostructuredArrow.map₂ (F := map gOne) (G := 𝟭 _)
  (eqToHom (Eq.trans b₁ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "f₀q" => CostructuredArrow.map₂ (F := map fZero) (G := 𝟭 _)
  (eqToHom (Eq.trans a₀ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "g₀q" => CostructuredArrow.map₂ (F := map gZero) (G := 𝟭 _)
  (eqToHom (Eq.trans b₀ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "fₘq" => CostructuredArrow.map₂ (F := map fMul) (G := 𝟭 _)
  (eqToHom (Eq.trans aₘ (Eq.symm (Functor.comp_id _)))) (𝟙 q)
local notation "gₘq" => CostructuredArrow.map₂ (F := map gMul) (G := 𝟭 _)
  (eqToHom (Eq.trans bₘ (Eq.symm (Functor.comp_id _)))) (𝟙 q)

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_native_modifications_over"]
theorem nativeScalarSliceModifications_over :
    (∀ x : CostructuredArrow πE q, (πE).map (totalModificationComponent σ₁ x.left).hom ≫
      ((g₁q).obj x).hom =
        ((f₁q).obj x).hom) ∧
    (∀ x : CostructuredArrow πE q, (πE).map (totalModificationComponent σ₀ x.left).hom ≫
      ((g₀q).obj x).hom =
        ((f₀q).obj x).hom) ∧
    (∀ x : CostructuredArrow πD₂ q, (πE).map (totalModificationComponent σₘ x.left).hom ≫
      ((gₘq).obj x).hom =
        ((fₘq).obj x).hom) := by
  have h₁ : ∀ x : CostructuredArrow πE q,
      (πE).map (totalModificationComponent σ₁ x.left).hom ≫ ((g₁q).obj x).hom =
        ((f₁q).obj x).hom := by
    intro x
    rw [(nativeScalarUnitZeroComponents_project L).1 x.left]
    simp [CostructuredArrow.map₂_obj_hom]
  have h₀ : ∀ x : CostructuredArrow πE q,
      (πE).map (totalModificationComponent σ₀ x.left).hom ≫ ((g₀q).obj x).hom =
        ((f₀q).obj x).hom := by
    intro x
    rw [(nativeScalarUnitZeroComponents_project L).2 x.left]
    simp [CostructuredArrow.map₂_obj_hom]
  have hₘ : ∀ x : CostructuredArrow πD₂ q,
      (πE).map (totalModificationComponent σₘ x.left).hom ≫ ((gₘq).obj x).hom =
        ((fₘq).obj x).hom := by
    intro x
    rw [nativeScalarMulComponent_project L x.left]
    simp [CostructuredArrow.map₂_obj_hom]
  exact ⟨h₁, h₀, hₘ⟩

end HodgeAtoms.Stack
