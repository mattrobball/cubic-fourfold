module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.incl_map_public.inclMap_comp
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

@[reassoc]
lemma lamG_comp {X₃ : C} {w₃ : X₃ ⟶ S} (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    (f₃ : Y ⟶ Over.mk w₃) {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    {x₃ : F.obj ⟨op (Over.mk w₃)⟩}
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂)
    (v' : (F.map f₂.op.toLoc).toFunctor.obj x₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj x₃) :
    lam f₁ f₂ v ≫ lam f₂ f₃ v' = lam f₁ f₃ (v ≫ v') := by
  unfold lam
  erw [inclMap_comp]
  simp

end Comparison

end HodgeAtoms.Stack
