module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modification_components
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_domain_equivalence
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison_equivalence
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_action_squares
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map.api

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

variable (q : X.CoGrothendieck)

local notation "res" q => (Over.forget q).op.toPseudofunctor
set_option hygiene false in
local notation "S₀γ" => scalarActionOnSite.{max vc w, max uc (w + 1), w, w + 1, w} L
local notation "γq" => costructuredArrowOverMap (map γ)
  (by simp only [← map_comp_eq]; rw [(nativeScalarAction_over L).1]) q
local notation "γs" => costructuredArrowOverMap (map S₀γ)
  (Pseudofunctor.CoGrothendieck.map_comp_forget S₀γ) q
local notation "γr" => map ((res q).whiskerLeft S₀γ)
local notation "cE" => costructuredArrowOverMap (totalStackComparison P)
  (totalStackComparison_over P) q
local notation "cD" => costructuredArrowOverMap (scalarDomainComparison (R := R) (P := P))
  (scalarDomainComparison_over (R := R) (P := P)) q
local notation "jE" => sliceTotalComparison P q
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

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restrict the native scalar action to the slice at `q`. The canonical equivalences compare
the marked native total categories with the total categories of the restricted site data.
The two action squares and the three modification comparisons use these same functors. -/
@[blueprint "def.scalar_induced_total_stack_affine_line_action.data_leaf3"]
def nativeScalarSliceAction :
    { mods : (f₁q ≅ g₁q) × (f₀q ≅ g₀q) × (fₘq ≅ gₘq) //
      (cE).IsEquivalence ∧ (cD).IsEquivalence ∧
      (jE).IsEquivalence ∧ (jD).IsEquivalence ∧
      (γq ⋙ cE = cD ⋙ γs) ∧ (γr ⋙ jE = jD ⋙ γs) ∧
      ScalarSliceModificationComponents L q mods.1 mods.2.1 mods.2.2 } := by
  let _ := private_decl% (totalStackComparison_isEquivalence P)
  let _ := private_decl% (scalarDomainComparison_isEquivalence (R := R) (P := P))
  let _ : IsIso (𝟙 q : q ⟶ q) := inferInstance
  exact ⟨⟨εq, ζq, μq⟩,
    by exact costructuredArrowOverMap_isEquivalence _ _ _,
    by exact costructuredArrowOverMap_isEquivalence _ _ _,
    sliceTotalComparison_isEquivalence P q, sliceTotalComparison_isEquivalence (S) q,
    (nativeScalarSliceAction_squares L q).1, (nativeScalarSliceAction_squares L q).2,
    nativeScalarSliceModification_components L q⟩

end HodgeAtoms.Stack
