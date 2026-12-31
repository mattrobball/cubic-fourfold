module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
public import Mathlib.CategoryTheory.Endomorphism

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

/-- At a fixed structure map the slice embeds fully faithfully in the extended stack. -/
theorem StackOver.ofSlice_exists_fullyFaithful {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S)) (U : Over S) :
    ∃ I : F.obj ⟨op U⟩ ⥤ (StackOver.ofSlice F hG hs).X.toSchPseudofunctor.obj ⟨op U.left⟩,
      Nonempty I.FullyFaithful :=
  ⟨inclFibre (F := F) U.left U.hom,
    ⟨Functor.FullyFaithful.ofFullyFaithful (inclFibre (F := F) U.left U.hom)⟩⟩

/-- Finite automorphism groups on each fibre over a structure map give finite automorphism
groups on the corresponding fibre of the extended stack. -/
theorem StackOver.ofSlice_finite_aut {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S)) (T : Scheme.{u})
    (h : ∀ (g : T ⟶ S) (ξ : F.obj ⟨op (Over.mk g)⟩), Finite (Aut ξ))
    (x : (StackOver.ofSlice F hG hs).X.toSchPseudofunctor.obj ⟨op T⟩) :
    Finite (Aut x) := by
  let y : (totalProj F).Fiber T := x
  let g := SliceExtension.g y
  let ξ : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq y).symm ▸ y.1.fiber
  let I := inclFibre (F := F) T g
  have hy : I.obj ξ = y := SliceExtension.mk_eta y
  have := h g ξ
  have hf := Functor.FullyFaithful.ofFullyFaithful I
  have hI : Finite (Aut (I.obj ξ)) :=
    Finite.of_equiv (Aut ξ) (Aut.isoEquiv.trans (hf.isoEquiv.trans Aut.isoEquiv.symm))
  rw [hy] at hI
  exact hI

/-- The projection of a strict slice object remembers its structure map. -/
theorem StackOver.ofSlice_toBase_mk {S T : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S)) (g : T ⟶ S)
    (x : F.obj ⟨op (Over.mk g)⟩) :
    ((StackOver.ofSlice F hG hs).toBase.app ⟨op T⟩).toFunctor.obj
        (SliceExtension.mk (F := F) g x) =
      (show (schemeStack S).toSchPseudofunctor.obj ⟨op T⟩ from ⟨⟨g⟩⟩) := by
  rfl

end HodgeAtoms.Stack
