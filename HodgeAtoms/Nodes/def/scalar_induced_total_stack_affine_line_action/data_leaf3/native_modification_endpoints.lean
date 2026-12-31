module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_operators
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_native_action
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_zero_section
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_over_base
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_domain_lift.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_zero_section_total_retraction
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_unit_right_endpoint_projection
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_zero_endpoint_projections
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_multiplication_endpoint_projections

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

local notation "fOne" => (𝟙 E : E ⟶ E)
local notation "gOne" => scalarSection true ≫ γ
local notation "fZero" => scalarSection false ≫ γ
local notation "gZero" => totalStackProj P ≫ scalarZeroSection L
local notation "fMul" => scalarMultiply ≫ γ
local notation "gMul" => scalarIterate γ ≫ γ

set_option backward.isDefEq.respectTransparency false in
/-- `πE` is the total projection from `E` to `X`; `πD₂` is the composite total projection
from the iterated scalar domain to `X`. The endpoint equations below are all stated after
projection to `X`. -/
@[blueprint "scalar_slice_native_endpoints_over"]
theorem nativeScalarSliceEndpoints_over :
    (map fOne ⋙ πE = πE) ∧
    (map gOne ⋙ πE = πE) ∧
    (map fZero ⋙ πE = πE) ∧
    (map gZero ⋙ πE = πE) ∧
    (map fMul ⋙ πE = πD₂) ∧
    (map gMul ⋙ πE = πD₂) := by
  have hOneLeft : map fOne ⋙ πE = πE := by
    simp [_root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_id_eq,
      Functor.id_comp]
  have hActionRaw : map (γ ≫ totalStackProj P) = map (prE ≫ totalStackProj P) := by
    rw [(nativeScalarAction_over L).1]
  have hAction : map γ ⋙ πE = πD := by
    calc
      map γ ⋙ πE = map γ ⋙ map (totalStackProj P) := rfl
      _ = map (γ ≫ totalStackProj P) :=
        (_root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_comp_eq γ
          (totalStackProj P)).symm
      _ = map (prE ≫ totalStackProj P) := hActionRaw
      _ = map prE ⋙ map (totalStackProj P) := by
        simpa using _root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_comp_eq prE
          (totalStackProj P)
      _ = πD := rfl
  have hSectionOne : map (scalarSection true) ⋙ πD = πE := by
    have hLift := scalarDomainLift_totalProjection
      (q := (𝟙 E : E ⟶ E))
      (r := fun T _ => (1 : R.obj T.as))
      (rMap := fun _ {_ _} _ => rfl)
      (rPull := fun _ _ => by simp)
    simpa [scalarSection,
      _root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_id_eq,
      Functor.id_comp] using hLift
  have hSectionZero : map (scalarSection false) ⋙ πD = πE := by
    have hLift := scalarDomainLift_totalProjection
      (q := (𝟙 E : E ⟶ E))
      (r := fun T _ => (0 : R.obj T.as))
      (rMap := fun _ {_ _} _ => rfl)
      (rPull := fun _ _ => by simp)
    simpa [scalarSection,
      _root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_id_eq,
      Functor.id_comp] using hLift
  have hMultiply : map scalarMultiply ⋙ πD = πD₂ := by
    have hLift := scalarDomainLift_totalProjection
      (q := prD ≫ prE)
      (r := fun T (a : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T) =>
        a.fst.1.as * a.snd.fst.1.as)
      (rMap := fun T {_x _y : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T}
        (k : _x ⟶ _y) => congrArg₂ (· * ·)
        (Discrete.eq_of_hom k.fst.1) (Discrete.eq_of_hom k.snd.fst.1))
      (rPull := fun {a b} f (x : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj a) =>
        map_mul (R.map f.as).hom x.fst.1.as x.snd.fst.1.as)
    calc
      map scalarMultiply ⋙ πD =
          map (scalarDomainLift (prD ≫ prE)
            (fun T (a : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
              (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T) =>
              a.fst.1.as * a.snd.fst.1.as)
            (fun T {_x _y : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
              (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T}
              (k : _x ⟶ _y) => congrArg₂ (· * ·)
                (Discrete.eq_of_hom k.fst.1) (Discrete.eq_of_hom k.snd.fst.1))
            (fun {a b} f (x : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
              (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj a) =>
              map_mul (R.map f.as).hom x.fst.1.as x.snd.fst.1.as)) ⋙
            map prE ⋙ πE := rfl
      _ = map (prD ≫ prE) ⋙ map (totalStackProj P) := hLift
      _ = πD₂ := by
        rw [_root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_comp_eq prD prE]
        rfl
  have hIterate : map (scalarIterate γ) ⋙ πD = πD₂ := by
    have hLift := scalarDomainLift_totalProjection
      (q := prD ≫ γ)
      (r := fun T (a : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T) => a.fst.1.as)
      (rMap := fun T {_x _y : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T}
        (k : _x ⟶ _y) => Discrete.eq_of_hom k.fst.1)
      (rPull := fun {a b} f (x : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
        (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj a) => rfl)
    calc
      map (scalarIterate γ) ⋙ πD =
          map (scalarDomainLift (prD ≫ γ)
            (fun T (a : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
              (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T) => a.fst.1.as)
            (fun T {_x _y : (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc}
              (scalarProdSnd R X) (prE ≫ totalStackProj P)).obj T}
              (k : _x ⟶ _y) => Discrete.eq_of_hom k.fst.1)
            (fun _ _ => rfl)) ⋙ map prE ⋙ πE := rfl
      _ = map (prD ≫ γ) ⋙ πE := hLift
      _ = map prD ⋙ map γ ⋙ πE := by
        rw [_root_.CategoryTheory.Pseudofunctor.CoGrothendieck.map_comp_eq prD γ]
        exact Functor.assoc (map prD) (map γ) πE
      _ = map prD ⋙ πD := by rw [hAction]
      _ = πD₂ := rfl
  have hZeroRetraction := scalarZeroSection_totalRetraction L
  have hOneRight := scalarSliceUnitRightEndpointProjection L hSectionOne hAction
  have hZeroPair := scalarSliceZeroEndpointProjections L hSectionZero hAction hZeroRetraction
  have hMulPair := scalarSliceMultiplicationEndpointProjections L hMultiply hIterate hAction
  exact ⟨hOneLeft, hOneRight, hZeroPair.1, hZeroPair.2, hMulPair.1, hMulPair.2⟩

end HodgeAtoms.Stack
