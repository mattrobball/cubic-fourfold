module
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public section
open CategoryTheory Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
namespace HodgeAtoms.Stack
universe v u w w'

variable {C : Type u} [Category.{v} C] {A : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w'}} {S T : C}

/-- For a pseudofunctor restricted to a slice, isomorphic objects of the slice extension have
isomorphic underlying objects. -/
theorem nonempty_iso_of_sliceExtension_mk_iso {g g' : T ⟶ S} (x y : A.obj ⟨op T⟩)
    (e : SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp A) g x ≅
      SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp A) g' y) :
    Nonempty (x ≅ y) := by
  obtain rfl : g = g' := SliceExtension.g_eq_of_hom e.hom
  exact ⟨(inclFibre (F := (Over.forget S).op.toPseudofunctor.comp A) T g).preimageIso e⟩

/-- The fibre component of an object of the slice extension isomorphic to `(g, y)` is isomorphic
to `y`. -/
theorem nonempty_fiber_iso_of_iso_mk {g : T ⟶ S}
    (a : (totalProj ((Over.forget S).op.toPseudofunctor.comp A)).Fiber T) (y : A.obj ⟨op T⟩)
    (e : a ≅ SliceExtension.mk (F := (Over.forget S).op.toPseudofunctor.comp A) g y) :
    let a' : ((Over.forget S).op.toPseudofunctor.comp A).obj
        ⟨op (Over.mk (SliceExtension.g a))⟩ := (SliceExtension.base_eq a).symm ▸ a.1.fiber
    Nonempty ((show A.obj ⟨op T⟩ from a') ≅ y) := by
  intro a'
  exact nonempty_iso_of_sliceExtension_mk_iso _ _ (eqToIso (SliceExtension.mk_eta a) ≪≫ e)

end HodgeAtoms.Stack
