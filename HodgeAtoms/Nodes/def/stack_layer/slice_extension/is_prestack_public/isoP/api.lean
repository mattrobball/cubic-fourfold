module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP

public section

open CategoryTheory Opposite
open CategoryTheory.Pseudofunctor.CoGrothendieck CategoryTheory.Functor
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped Bicategory

universe w w' v₁ u₁

namespace HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

variable {C : Type u₁} [Category.{v₁} C] {S : C}
variable {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}
open SliceExtension

variable {Y : Over S} {X₁ : C} {w₁ : X₁ ⟶ S}

/-- `isoP` is the `eqToIso` induced by `pullObj_mk`. -/
theorem isoP_eq (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    isoP f₁ x₁ = eqToIso (pullObj_mk f₁ x₁) := by
  rfl

/-- The forward map of `isoP` is the `eqToHom` induced by `pullObj_mk`. -/
theorem isoP_hom (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP f₁ x₁).hom = eqToHom (pullObj_mk f₁ x₁) := by
  rw [isoP_eq]
  rfl

/-- The inverse map of `isoP` is the `eqToHom` induced by the symmetric `pullObj_mk`. -/
theorem isoP_inv (f₁ : Y ⟶ Over.mk w₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP f₁ x₁).inv = eqToHom (pullObj_mk f₁ x₁).symm := by
  rw [isoP_eq]
  rfl

/-- Along a slice arrow given by a `homMk`, the underlying first component of the
forward map of `isoP` is the identity. -/
theorem isoP_homMk_hom_fst {X : C} (f : X ⟶ X₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP (Over.homMk f rfl : Over.mk (f ≫ w₁) ⟶ Over.mk w₁) x₁).hom.1 = 𝟙 _ := by
  rfl

/-- Along a slice arrow given by a `homMk`, the underlying first component of the
inverse map of `isoP` is the identity. -/
theorem isoP_homMk_inv_fst {X : C} (f : X ⟶ X₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP (Over.homMk f rfl : Over.mk (f ≫ w₁) ⟶ Over.mk w₁) x₁).inv.1 = 𝟙 _ := by
  rfl

/-- Along a slice arrow given by a `homMk`, the forward map of `isoP` is the identity. -/
theorem isoP_homMk_hom {X : C} (f : X ⟶ X₁) (x₁ : F.obj ⟨op (Over.mk w₁)⟩) :
    (isoP (Over.homMk f rfl : Over.mk (f ≫ w₁) ⟶ Over.mk w₁) x₁).hom = 𝟙 _ := by
  rfl

end HodgeAtoms.Stack
