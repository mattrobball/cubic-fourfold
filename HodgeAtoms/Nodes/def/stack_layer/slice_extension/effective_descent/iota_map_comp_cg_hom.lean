module

public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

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

section CoGroth

variable {B : Type u₂} [Category.{v₂} B] {G : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{v₃, u₃}}

lemma ι_map_comp_cgHom {X Y : B} {a a' : G.obj ⟨op X⟩} {y : G.obj ⟨op Y⟩} (f : X ⟶ Y)
    (u : a ⟶ a') (v : a' ⟶ (G.map f.op.toLoc).toFunctor.obj y) :
    (ι G X).map u ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a'⟩) (Y := ⟨Y, y⟩) f v) = (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a⟩) (Y := ⟨Y, y⟩) f (u ≫ v)) := by
  calc (ι G X).map u ≫ (CategoryTheory.Pseudofunctor.CoGrothendieck.Hom.mk (X := ⟨X, a'⟩) (Y := ⟨Y, y⟩) f v)
      = (ι G X).map u ≫ ((ι G X).map v ≫ cartesianLift y f) := by
        rw [ι_map_comp_cartesianLift]
    _ = ((ι G X).map u ≫ (ι G X).map v) ≫ cartesianLift y f := (Category.assoc _ _ _).symm
    _ = _ := by rw [← Functor.map_comp, ι_map_comp_cartesianLift]

end CoGroth

end HodgeAtoms.Stack
