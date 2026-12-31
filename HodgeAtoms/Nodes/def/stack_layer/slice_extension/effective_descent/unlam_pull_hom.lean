module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_pull_hom
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

noncomputable section

universe w w' v₁ u₁ v₂ u₂ v₃ u₃

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}

section Comparison

variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

open SliceExtension

variable {Y : Over S} {X₁ X₂ : C} {w₁ : X₁ ⟶ S} {w₂ : X₂ ⟶ S}

lemma unlam_pullHom {Y'' : Over S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (m : (pull f₁.left).obj (SliceExtension.mk w₁ x₁) ⟶ (pull f₂.left).obj (SliceExtension.mk w₂ x₂))
    (g : Y'' ⟶ Y) (gf₁ : Y'' ⟶ Over.mk w₁) (gf₂ : Y'' ⟶ Over.mk w₂) (h₁ : g ≫ f₁ = gf₁)
    (h₂ : g ≫ f₂ = gf₂) :
    pullHom (unlam f₁ f₂ m) g gf₁ gf₂ h₁ h₂ =
      unlam gf₁ gf₂ (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := sliceExtension F)
        m g.left gf₁.left gf₂.left (by rw [← h₁]; rfl)
        (by rw [← h₂]; rfl)) := by
  apply lamG_injective gf₁ gf₂
  rw [lamG_pullHom, lamG_unlam, lamG_unlam]

end Comparison

end HodgeAtoms.Stack
