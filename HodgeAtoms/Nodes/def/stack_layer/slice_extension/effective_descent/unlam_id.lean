module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_injective
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.lam_g_id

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

@[simp]
lemma unlam_id (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    unlam f₁ f₁ (𝟙 ((pull f₁.left).obj (SliceExtension.mk w₁ x₁))) = 𝟙 _ := by
  apply lamG_injective f₁ f₁
  rw [lamG_unlam, lamG_id]

end Comparison

end HodgeAtoms.Stack
