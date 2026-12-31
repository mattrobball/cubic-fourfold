module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.induced_pull_incl_map_iso_p_inv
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

/-- Pulling back a fibre inclusion along `f₁` composes through `lam` on the image
of `u` under `F(f₁)`. -/
@[reassoc]
lemma inducedPull_inclMap_lamG (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    {x₁ x₁' : F.obj ⟨op (Over.mk w₁)⟩} {x₂ : F.obj ⟨op (Over.mk w₂)⟩} (u : x₁ ⟶ x₁')
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁' ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂) :
    (pull f₁.left).map (((inclFibre _ _).map u) : (SliceExtension.mk w₁ x₁) ⟶ _) ≫ lam f₁ f₂ v =
      lam f₁ f₂ ((F.map f₁.op.toLoc).toFunctor.map u ≫ v) := by
  unfold lam
  rw [← Category.assoc ((pull f₁.left).map (((inclFibre _ _).map u) : SliceExtension.mk w₁ x₁ ⟶ _)),
    inducedPull_inclMap_isoP_inv f₁ u, Category.assoc]
  erw [inclMap_comp_assoc]

end Comparison

end HodgeAtoms.Stack
