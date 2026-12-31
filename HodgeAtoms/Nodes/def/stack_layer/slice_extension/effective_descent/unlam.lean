module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam

public section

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

/-- The inverse of `lam`. -/
def unlam (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
    {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (m : (pull f₁.left).obj (SliceExtension.mk w₁ x₁) ⟶ (pull f₂.left).obj (SliceExtension.mk w₂ x₂)) :
    (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂ :=
  (inclFibre Y.left Y.hom).preimage ((isoP f₁ x₁).hom ≫ m ≫ (isoP f₂ x₂).inv)

@[simp]
lemma lamG_unlam (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
    {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (m : (pull f₁.left).obj (SliceExtension.mk w₁ x₁) ⟶ (pull f₂.left).obj (SliceExtension.mk w₂ x₂)) :
    lam f₁ f₂ (unlam f₁ f₂ m) = m := by
  simp [lam, unlam]

@[simp]
lemma unlam_lamG (f₁ : Y ⟶ Over.mk w₁) (f₂ : Y ⟶ Over.mk w₂) {x₁ : F.obj ⟨op (Over.mk w₁)⟩}
    {x₂ : F.obj ⟨op (Over.mk w₂)⟩}
    (v : (F.map f₁.op.toLoc).toFunctor.obj x₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj x₂) :
    unlam f₁ f₂ (lam f₁ f₂ v) = v := by
  simp [lam, unlam]

end Comparison

end HodgeAtoms.Stack
