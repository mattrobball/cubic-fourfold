module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.fac_w
public import Mathlib.CategoryTheory.Sites.Descent.DescentData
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

section Lam

variable {T : C} {g : T ⟶ S} {ι : Type*} {X : ι → C} {w : ∀ i, X i ⟶ S}
  (φ : ∀ i, Over.mk (w i) ⟶ Over.mk g)

/-- The gluing morphisms of `lamObj`. -/
def lamHom (D : F.DescentData φ) {Y : C} (q : Y ⟶ T) {i₁ i₂ : ι} (f₁ : Y ⟶ X i₁)
    (f₂ : Y ⟶ X i₂) (hf₁ : f₁ ≫ (φ i₁).left = q) (hf₂ : f₂ ≫ (φ i₂).left = q) :
    (pull f₁).obj (SliceExtension.mk (w i₁) (D.obj i₁)) ⟶ (pull f₂).obj (SliceExtension.mk (w i₂) (D.obj i₂)) :=
  lam (Y := Over.mk (q ≫ g)) (Over.homMk f₁ (fac_w φ hf₁)) (Over.homMk f₂ (fac_w φ hf₂))
    (D.hom (Y := Over.mk (q ≫ g)) (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk g) q rfl)
      (i₁ := i₁) (i₂ := i₂)
      (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₁)) f₁ (fac_w φ hf₁))
      (Over.homMk (U := Over.mk (q ≫ g)) (V := Over.mk (w i₂)) f₂ (fac_w φ hf₂))
      (Over.OverMorphism.ext hf₁) (Over.OverMorphism.ext hf₂))

end Lam

end Comparison

end HodgeAtoms.Stack
