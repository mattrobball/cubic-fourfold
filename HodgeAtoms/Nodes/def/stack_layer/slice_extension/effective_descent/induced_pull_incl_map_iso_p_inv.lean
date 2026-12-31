module

import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cartesian_lift_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP_inv_fac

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
lemma inducedPull_inclMap_isoP_inv (f₁ : Y ⟶ Over.mk w₁) {x₁ x₁' : F.obj ⟨op (Over.mk w₁)⟩}
    (u : x₁ ⟶ x₁') :
    (pull f₁.left).map (((inclFibre _ _).map u) : (SliceExtension.mk w₁ x₁) ⟶ _) ≫ (isoP f₁ x₁').inv =
      (isoP f₁ x₁).inv ≫ ((inclFibre _ _).map ((F.map f₁.op.toLoc).toFunctor.map u)) := by
  have : IsStronglyCartesian (totalProj F) f₁.left
      (show (SliceExtension.mk Y.hom ((F.map f₁.op.toLoc).toFunctor.obj x₁')).1 ⟶
        (⟨Over.mk w₁, x₁'⟩ : ∫ᶜ F) from cartesianLift x₁' f₁) :=
    cartesianLift_isStronglyCartesian (F := F) f₁ x₁'
  refine ext_of_cart f₁.left
    (show (SliceExtension.mk Y.hom ((F.map f₁.op.toLoc).toFunctor.obj x₁')).1 ⟶
        (⟨Over.mk w₁, x₁'⟩ : ∫ᶜ F) from cartesianLift x₁' f₁) ?_
  rw [comp_val, comp_val, Category.assoc, Category.assoc]
  refine (congrArg (fun t => ((pull f₁.left).map (((inclFibre _ _).map u) : (SliceExtension.mk w₁ x₁) ⟶ _)).1 ≫ t)
    (isoP_inv_fac f₁ x₁')).trans ?_
  refine (pullMap_fac _ _).trans ?_
  simp only [inclFibre]
  refine Eq.trans ?_ (congrArg (fun t => (isoP f₁ x₁).inv.1 ≫ t)
    (cartesianLift_comp_ι_map (G := F) f₁ u))
  refine Eq.trans ?_ (Category.assoc _ _ _)
  rw [isoP_inv_fac]
  rfl

end Comparison

end HodgeAtoms.Stack
