module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iso_p_hom_induced_pull_incl_map

public section

open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

set_option backward.isDefEq.respectTransparency false

universe w w' v₁ u₁

namespace HodgeAtoms.Stack

variable {C : Type u₁} [Category.{v₁} C] {S : C}
  {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w, w'}}

/-- Pulling back a morphism of the slice extension which comes from a fibre is the pullback in
the fibres over the slice. -/
@[blueprint "HodgeAtoms.Stack.pull_map_inclFibre"]
theorem pull_map_inclFibre {T T' : C} (f : T' ⟶ T) (g : T ⟶ S)
    {x₁ x₂ : F.obj ⟨op (Over.mk g)⟩} (u : x₁ ⟶ x₂) :
    (SliceExtension.pull (F := F) f).map
        (((inclFibre (F := F) T g).map u :
          SliceExtension.mk (F := F) g x₁ ⟶ SliceExtension.mk (F := F) g x₂)) =
      (inclFibre (F := F) T' (f ≫ g)).map
        ((F.map (Over.homMk f rfl : Over.mk (f ≫ g) ⟶ Over.mk g).op.toLoc).toFunctor.map u) := by
  let fOver : Over.mk (f ≫ g) ⟶ Over.mk g := Over.homMk f rfl
  have h := isoP_hom_inducedPull_inclMap (F := F) fOver u
  have h1 : (isoP (F := F) fOver x₁).hom = 𝟙 _ := isoP_homMk_hom (F := F) f x₁
  have h2 : (isoP (F := F) fOver x₂).hom = 𝟙 _ := isoP_homMk_hom (F := F) f x₂
  rw [h1, h2] at h
  erw [Category.id_comp, Category.comp_id] at h
  exact h

end HodgeAtoms.Stack
