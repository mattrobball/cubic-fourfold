module

public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import all HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public section

open CategoryTheory Opposite
open scoped Bicategory

universe u v w w'

namespace HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension

theorem mk_fiber_cast {C : Type u} [Category.{v} C] {S T : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}}
    (f : T ⟶ S) (x : F.obj ⟨op (Over.mk f)⟩) :
    ((base_eq (mk (F := F) f x)).symm ▸ (mk (F := F) f x).1.fiber :
      F.obj ⟨op (Over.mk (g (mk (F := F) f x)))⟩) = x := by
  rfl

end HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
