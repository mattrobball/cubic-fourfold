module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modifications_over
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_vertical_maps
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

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

local notation "res" q => (Over.forget q).op.toPseudofunctor
local notation "E_q" => CostructuredArrow πE q
local notation "D₂_q" => CostructuredArrow πD₂ q
local notation "P_q" => (res q).comp P
local notation "MarkedP" => CostructuredArrow (forget P) q
local notation "ιq" h => ι P_q (Over.mk h)

set_option hygiene false in
local notation "S₀γ" => scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L
local notation "γq" => costructuredArrowOverMap (map γ)
  (by simp only [← map_comp_eq]; rw [(nativeScalarAction_over L).1]) q
local notation "γs" => costructuredArrowOverMap (map S₀γ)
  (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q
local notation "γr" => map ((res q).whiskerLeft S₀γ)
local notation "cE" =>
  (costructuredArrowOverMap (totalStackComparison P) (totalStackComparison_over P) q :
      E_q ⥤ MarkedP)
local notation "cD" => costructuredArrowOverMap (scalarDomainComparison (R := R) (P := P))
  (scalarDomainComparison_over (R := R) (P := P)) q
local notation "jE" => (sliceTotalComparison P q : (P_q).CoGrothendieck ⥤ MarkedP)
local notation "jD" => sliceTotalComparison (S) q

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

local notation "εq" => scalarSliceModification q σ₁ a₁ b₁
  (nativeScalarSliceModifications_over L q).1
local notation "ζq" => scalarSliceModification q σ₀ a₀ b₀
  (nativeScalarSliceModifications_over L q).2.1
local notation "μq" => scalarSliceModification q σₘ aₘ bₘ
  (nativeScalarSliceModifications_over L q).2.2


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
@[blueprint "scalar_slice_native_modification_component_zero"]
theorem nativeScalarSliceModificationComponentZero :
    ∀ x : E_q, HEq ((cE).map ((ζq).hom.app x))
      ((jE).map ((ιq x.hom).map
        ((L.scalarZero ((πE).obj x.left)).hom.app x.left.fiber.fiber))) := by
  intro x
  rw [costructuredArrowOverMap_def]
  let β := eqToHom ((totalStackComparison_over P).trans (CategoryTheory.Functor.comp_id _).symm)
  apply costructuredArrow_hom_heq
  · refine CostructuredArrow.obj_ext _ _
      (CostructuredArrow.map₂_obj_left (F := totalStackComparison P) (G := 𝟭 _)
        β (𝟙 q) ((f₀q).obj x)) ?_
    simp [CostructuredArrow.map₂_obj_hom, sliceTotalComparison_obj_hom]
    exact Category.id_comp x.hom
  · refine CostructuredArrow.obj_ext _ _
      (CostructuredArrow.map₂_obj_left (F := totalStackComparison P) (G := 𝟭 _)
        β (𝟙 q) ((g₀q).obj x)) ?_
    simp [CostructuredArrow.map₂_obj_hom, sliceTotalComparison_obj_hom]
    exact Category.id_comp x.hom
  · have hu := scalarSliceModification_hom_app_left q σ₀ a₀ b₀
      (nativeScalarSliceModifications_over L q).2.1 x
    erw [totalModificationComponent_hom, nativeScalarZero_hom_app] at hu
    have ht := congrArg (totalStackComparison P).map hu
    erw [totalStackComparison_ι, coGrothendieckPrecomp_ι] at ht
    have hs := sliceTotalComparison_map_left P q ((ιq x.hom).map
      ((L.scalarZero ((πE).obj x.left)).hom.app x.left.fiber.fiber))
    erw [coGrothendieckPrecomp_ι] at hs
    have hv := CostructuredArrow.map₂_map_left (F := totalStackComparison P) (G := 𝟭 _)
      β (𝟙 q) ((ζq).hom.app x)
    exact heq_of_eq (hv.trans (ht.trans hs.symm))

end HodgeAtoms.Stack
