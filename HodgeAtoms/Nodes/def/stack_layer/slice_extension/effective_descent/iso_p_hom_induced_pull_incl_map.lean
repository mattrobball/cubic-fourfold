module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.induced_pull_incl_map_iso_p_inv
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP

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
lemma isoP_hom_inducedPull_inclMap (f₂ : Y ⟶ Over.mk w₂) {x₂ x₂' : F.obj ⟨op (Over.mk w₂)⟩}
    (u : x₂ ⟶ x₂') :
    (isoP f₂ x₂).hom ≫ (pull f₂.left).map (((inclFibre _ _).map u) : (SliceExtension.mk w₂ x₂) ⟶ _) =
      ((inclFibre _ _).map ((F.map f₂.op.toLoc).toFunctor.map u)) ≫ (isoP f₂ x₂').hom := by
  apply (cancel_mono (isoP f₂ x₂').inv).1
  calc
    _ = (isoP f₂ x₂).hom ≫
          ((pull f₂.left).map (((inclFibre _ _).map u) : SliceExtension.mk w₂ x₂ ⟶ _) ≫ (isoP f₂ x₂').inv) :=
      Category.assoc _ _ _
    _ = (isoP f₂ x₂).hom ≫ ((isoP f₂ x₂).inv ≫ ((inclFibre _ _).map ((F.map f₂.op.toLoc).toFunctor.map u))) :=
      congrArg (fun m => (isoP f₂ x₂).hom ≫ m) (inducedPull_inclMap_isoP_inv f₂ u)
    _ = _ := by simp

end Comparison

end HodgeAtoms.Stack
