module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.incl_map_public.inclMap_id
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

@[simp]
lemma lamG_id (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    lam f₁ f₁ (𝟙 ((F.map f₁.op.toLoc).toFunctor.obj x₁)) = 𝟙 _ := by
  unfold lam
  erw [inclMap_id]
  simp

end Comparison

end HodgeAtoms.Stack
