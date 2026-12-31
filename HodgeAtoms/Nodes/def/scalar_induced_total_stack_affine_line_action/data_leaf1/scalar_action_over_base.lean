module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback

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
set_option hygiene false in
local notation "prD" => TauCeti.Stack.twoFiberProduct.snd.{w+1, w, vc, uc} (scalarProdSnd R X) (prE ≫ totalStackProj P)

local notation "E" => totalStack P
local notation "γ" => nativeScalarAction L
local notation "oneAction" => scalarSection true ≫ γ
local notation "zeroAction" => scalarSection false ≫ γ
local notation "zeroProjection" => totalStackProj P ≫ scalarZeroSection L
local notation "productAction" => scalarMultiply ≫ γ
local notation "iteratedAction" => scalarIterate (nativeScalarAction L) ≫ γ

set_option backward.isDefEq.respectTransparency false in
@[blueprint "scalar_action_over_base"]
theorem nativeScalarAction_over :
    (γ ≫ totalStackProj P = prE ≫ totalStackProj P) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (E).obj T),
      ((nativeScalarOne L).hom.as.app T |>.toNatTrans.app e).base = 𝟙 e.base) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (e : (E).obj T),
      ((nativeScalarZero L).hom.as.app T |>.toNatTrans.app e).base = 𝟙 e.base) ∧
    (∀ (T : LocallyDiscrete Cᵒᵖ) (a : (D₂).obj T),
      ((nativeScalarMul L).hom.as.app T |>.toNatTrans.app a).base = 𝟙 a.snd.snd.base) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have happ : ∀ T, (γ ≫ totalStackProj P).app T = (prE ≫ totalStackProj P).app T := by
      intro T
      apply Cat.Hom.ext
      simp only [Pseudofunctor.StrongTrans.comp_app, Cat.Hom.comp_toFunctor]
      refine CategoryTheory.Functor.ext (fun x => rfl) ?_
      intro x y k
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    have hnat : ∀ {a b} (u : a ⟶ b),
        (γ ≫ totalStackProj P).naturality u = (prE ≫ totalStackProj P).naturality u := by
      intro a b u
      apply Iso.ext
      apply Cat.Hom₂.ext
      ext x
      rfl
    have hfields : ∀ (F G : D ⟶ X),
        (∀ T, F.app T = G.app T) →
        (∀ {a b} (u : a ⟶ b), HEq (F.naturality u) (G.naturality u)) → F = G := by
      intro F G hF hG
      cases F with | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
      cases G with | mk app₂ nat₂ nn₂ ni₂ nc₂ =>
      have happ' : app₁ = app₂ := funext fun T => hF T
      subst happ'
      congr 1
      funext a b u
      exact eq_of_heq (hG u)
    exact hfields _ _ happ (fun {a b} u => heq_of_eq (hnat u))
  · intro T e
    rfl
  · intro T e
    rfl
  · intro T a
    rfl

end HodgeAtoms.Stack
