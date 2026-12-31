module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.native_modifications_over
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_over
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_native_modification_component_unit
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_native_modification_component_zero
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.scalar_slice_native_modification_component_mul
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.costructured_arrow_over_map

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
/-- The component property of the specified isomorphisms `ε`, `ζ` and `μ` on marked
objects over `q`. The first two are between functors from `E_q` to `E_q`; the third is
between functors from `D₂_q` to `E_q`. The marked lift `cE` of `totalStackComparison P`
sends each forward component to a morphism in `MarkedP`. We compare it by heterogeneous
equality with the image under `jE` of the corresponding Picard comparison, included in
the total category of `P_q` at the slice object given by the input object's marking.
The comparisons are `L.scalarOne` inverted, `L.scalarZero` forward, and `L.scalarMul`
forward at the two scalar coordinates. -/
def ScalarSliceModificationComponents (ε : f₁q ≅ g₁q) (ζ : f₀q ≅ g₀q) (μ : fₘq ≅ gₘq) :
    Prop :=
  letI := L.monoidal
  (∀ x : E_q,
    HEq ((cE).map (ε.hom.app x))
      ((jE).map ((ιq x.hom).map
        ((L.scalarOne ((πE).obj x.left)).inv.app x.left.fiber.fiber)))) ∧
  (∀ x : E_q,
    HEq ((cE).map (ζ.hom.app x))
      ((jE).map ((ιq x.hom).map
        ((L.scalarZero ((πE).obj x.left)).hom.app x.left.fiber.fiber)))) ∧
  (∀ x : D₂_q,
    HEq ((cE).map (μ.hom.app x))
      ((jE).map ((ιq x.hom).map
        ((L.scalarMul ((πD₂).obj x.left) x.left.fiber.fst.1.as
          x.left.fiber.snd.fst.1.as).hom.app x.left.fiber.snd.snd.fiber))))

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_slice_native_modification_components"]
theorem nativeScalarSliceModification_components :
    ScalarSliceModificationComponents L q εq ζq μq := by
  dsimp only [ScalarSliceModificationComponents]
  exact ⟨nativeScalarSliceModificationComponentUnit L q,
    nativeScalarSliceModificationComponentZero L q,
    nativeScalarSliceModificationComponentMul L q⟩

end HodgeAtoms.Stack
