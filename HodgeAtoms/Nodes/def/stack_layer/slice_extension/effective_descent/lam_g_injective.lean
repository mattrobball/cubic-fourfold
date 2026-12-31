module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.unlam
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam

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

lemma lamG_injective (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
    {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    {v v' : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂}
    (h : lam f₁ f₂ v = lam f₁ f₂ v') : v = v' := by
  rw [← unlam_lamG f₁ f₂ v, h, unlam_lamG]

end Comparison

end HodgeAtoms.Stack
