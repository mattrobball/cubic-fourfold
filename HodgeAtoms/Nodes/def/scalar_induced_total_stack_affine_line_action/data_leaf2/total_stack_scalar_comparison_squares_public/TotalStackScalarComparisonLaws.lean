module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_naturality
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionOnArrow
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_coherence_public.scalarActionPreservesZero
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares

public noncomputable section

open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L

local notation "Dₑ" => scalarDomainMorphism F.toStrongTrans

variable (K : PicardStackScalarCompatibility LP LQ F)

set_option hygiene false in
local notation "D₂(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X)
    (TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P) ≫ totalStackProj P)

set_option hygiene false in
local notation "point(" P ", " s ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk (s), (e).base) (e) (Iso.refl _) : (D(P)).obj _)

set_option hygiene false in
local notation "pairPoint(" P ", " s ", " t ", " e ")" =>
  (CategoricalPullback.mk (Discrete.mk (s), (e).base) (point(P, t, e)) (Iso.refl _) : (D₂(P)).obj _)

local notation "at(" f ", " T ")" => ((f).app (T)).toFunctor
local notation "component(" i ", " T ", " a ")" => ((i).hom.as.app (T)).toNatTrans.app (a)
local notation "act(" L ", " T ", " s ", " e ")" => at(γ(L), T).obj (point(_, s, e))

set_option backward.isDefEq.respectTransparency false in
/-- Verticality of the two comparison isomorphisms and compatibility with the
unit, zero, multiplication and Picard-unit comparisons at canonical scalar points. -/
def TotalStackScalarComparisonLaws
    (β : γ(LP) ≫ Fₑ ≅ Dₑ ≫ γ(LQ)) (ζ : z(LP) ≫ Fₑ ≅ z(LQ)) : Prop :=
  (∀ (T : LocallyDiscrete Cᵒᵖ) (a : (D(P)).obj T),
    (component(β, T, a)).base = 𝟙 a.snd.base) ∧
  (∀ (T : LocallyDiscrete Cᵒᵖ) (x : X.obj T),
    (component(ζ, T, x)).base = 𝟙 x) ∧
  (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
    at(Fₑ, T).map (component(nativeScalarOne LP, T, e)) ≫ component(β, T, point(P, 1, e)) =
      component(nativeScalarOne LQ, T, at(Fₑ, T).obj e)) ∧
  (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (totalStack P).obj T),
    at(Fₑ, T).map (component(nativeScalarZero LP, T, e)) ≫ component(ζ, T, e.base) =
      component(β, T, point(P, 0, e)) ≫ component(nativeScalarZero LQ, T, at(Fₑ, T).obj e)) ∧
  (∀ (T : LocallyDiscrete Cᵒᵖ) (s t : R.obj T.as) (e : (totalStack P).obj T),
    component(β, T, point(P, s * t, e)) ≫
        component(nativeScalarMul LQ, T, pairPoint(Q, s, t, at(Fₑ, T).obj e)) =
      at(Fₑ, T).map (component(nativeScalarMul LP, T, pairPoint(P, s, t, e))) ≫
        component(β, T, point(P, s, act(LP, T, t, e))) ≫
        scalarActionOnArrow LQ T s (component(β, T, point(P, t, e)))) ∧
  (∀ (T : LocallyDiscrete Cᵒᵖ) (s : R.obj T.as) (x : X.obj T),
    component(β, T, point(P, s, at(z(LP), T).obj x)) ≫
        scalarActionOnArrow LQ T s (component(ζ, T, x)) ≫
        (scalarActionPreservesZero LQ T s x).hom =
      at(Fₑ, T).map (scalarActionPreservesZero LP T s x).hom ≫ component(ζ, T, x))







set_option backward.isDefEq.respectTransparency false in
@[blueprint "total_stack_scalar_comparison_squares"]
theorem totalStackScalarComparison_laws :
    TotalStackScalarComparisonLaws LP LQ F
      (totalStackEquivariance LP LQ F K) ((totalStackZeroComparison LP LQ F K).val) := by
  exact ⟨totalStackScalarComparison_vertical_equivariance LP LQ F K,
    totalStackScalarComparison_vertical_zero LP LQ F K,
    totalStackScalarComparison_one LP LQ F K,
    totalStackScalarComparison_zero LP LQ F K,
    totalStackScalarComparison_mul LP LQ F K,
    totalStackScalarComparison_unit LP LQ F K⟩

end HodgeAtoms.Stack
