module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Quiv
import Mathlib.CategoryTheory.Monoidal.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory Limits Bicategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w w' a b

attribute [local instance] CategoryTheory.uliftCategory

/-! ### Generic bicategorical helpers for strong transformations into `Cat` -/




lemma cat_strongTrans_nat_comp_ext {C₀ C₁ C₂ D₀ D₁ D₂ : Cat.{a, b}}
    {k₁ : C₀ ⟶ C₁} {k₂ : C₁ ⟶ C₂} {k₁₂ : C₀ ⟶ C₂}
    {h₁ : D₀ ⟶ D₁} {h₂ : D₁ ⟶ D₂} {h₁₂ : D₀ ⟶ D₂}
    {f₀ : C₀ ⟶ D₀} {f₁ : C₁ ⟶ D₁} {f₂ : C₂ ⟶ D₂}
    (μ₁₂ : k₁₂ ≫ f₂ ⟶ f₀ ≫ h₁₂)
    (μ₁ : k₁ ≫ f₁ ⟶ f₀ ≫ h₁) (μ₂ : k₂ ≫ f₂ ⟶ f₁ ≫ h₂)
    (cK : k₁₂ ⟶ k₁ ≫ k₂) (cH : h₁₂ ⟶ h₁ ≫ h₂)
    (h : ∀ x : C₀,
      μ₁₂.toNatTrans.app x ≫ cH.toNatTrans.app (f₀.toFunctor.obj x) =
        f₂.toFunctor.map (cK.toNatTrans.app x) ≫
          μ₂.toNatTrans.app (k₁.toFunctor.obj x) ≫
          h₂.toFunctor.map (μ₁.toNatTrans.app x)) :
    μ₁₂ ≫ f₀ ◁ cH =
      cK ▷ f₂ ≫ (Bicategory.associator k₁ k₂ f₂).hom ≫ k₁ ◁ μ₂ ≫
        (Bicategory.associator k₁ f₁ h₂).inv ≫ μ₁ ▷ h₂ ≫
        (Bicategory.associator f₀ h₁ h₂).hom := by
  apply Cat.Hom₂.ext
  ext x
  simpa only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl,
    Category.id_comp, Category.comp_id] using h x

/-! ### Abstract lifting of strong transformations along a fibrewise faithful transformation -/

section AbstractLift










end AbstractLift

/-! ### Slice-extension base change along `r : W ⟶ T` -/



section SlicePullback




end SlicePullback

/-! ### Base change on the affine-line action domain -/


end HodgeAtoms.Stack
