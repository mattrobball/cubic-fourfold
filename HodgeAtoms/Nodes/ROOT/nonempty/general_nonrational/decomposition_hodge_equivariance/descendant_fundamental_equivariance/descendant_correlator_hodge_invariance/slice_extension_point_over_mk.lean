module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre

public section

open CategoryTheory Opposite
open scoped Bicategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe v₁ u₁ w w'

/-- Every object of a slice-extension fibre over `T` comes from a slice object over
`Over.mk c` for a structure map `c : T ⟶ S`: taking `c` to be the underlying map of the
object (`SliceExtension.g`) and `y` its fibre component, the object is the fibre inclusion
of `y`. -/
@[blueprint "slice_extension_point_over_mk"]
theorem sliceExtension_point_over_mk {C : Type u₁} [Category.{v₁} C] {S : C}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{w', w}} (T : C)
    (x : (sliceExtension F).obj ⟨op T⟩) :
    ∃ (c : T ⟶ S) (y : F.obj ⟨op (Over.mk c)⟩),
      Nonempty (x ≅ (inclFibre (F := F) T c).obj y) := by
  exact ⟨SliceExtension.g x,
    (SliceExtension.base_eq x).symm ▸ x.1.fiber,
    ⟨eqToIso (SliceExtension.mk_eta x).symm⟩⟩

end HodgeAtoms.Stack
