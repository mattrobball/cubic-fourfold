module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map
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
lemma lamG_inducedPull_inclMap (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂)
    {x₁ : F.obj ⟨op (Over.mk w₁)⟩} {x₂ x₂' : F.obj ⟨op (Over.mk w₂)⟩} (u : x₂ ⟶ x₂')
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂) :
    lam f₁ f₂ v ≫ (pull f₂.left).map (((inclFibre _ _).map u) : (SliceExtension.mk w₂ x₂) ⟶ _) =
      lam f₁ f₂ (v ≫ (F.map f₂.op.toLoc).toFunctor.map u) := by
  unfold lam
  rw [Category.assoc, Category.assoc]
  rw [isoP_hom_inducedPull_inclMap]
  erw [inclMap_comp_assoc]

end Comparison

end HodgeAtoms.Stack
