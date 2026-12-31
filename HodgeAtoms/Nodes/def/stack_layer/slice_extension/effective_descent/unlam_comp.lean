module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_comp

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

lemma unlam_comp {X₃ : C} {w₃ : X₃ ⟶ S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    (f₃ : Y ⟶ Over.mk w₃) {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    {x₃ : F.obj ⟨op (Over.mk w₃)⟩}
    (m : (pull f₁.left).obj (SliceExtension.mk w₁ x₁) ⟶ (pull f₂.left).obj (SliceExtension.mk w₂ x₂))
    (m' : (pull f₂.left).obj (SliceExtension.mk w₂ x₂) ⟶ (pull f₃.left).obj (SliceExtension.mk w₃ x₃)) :
    unlam f₁ f₂ m ≫ unlam f₂ f₃ m' = unlam f₁ f₃ (m ≫ m') := by
  apply lamG_injective f₁ f₃
  rw [← lamG_comp, lamG_unlam, lamG_unlam, lamG_unlam]

end Comparison

end HodgeAtoms.Stack
