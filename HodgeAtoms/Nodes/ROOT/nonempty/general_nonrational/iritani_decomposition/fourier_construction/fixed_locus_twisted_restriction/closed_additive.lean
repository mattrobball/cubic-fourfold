module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero
import Mathlib.CategoryTheory.Adjunction.Limits

public section

open CategoryTheory MonoidalCategory CategoryTheory.Limits
namespace HodgeAtoms.Stack

/-- On a braided closed category with zero and binary biproducts, the
tensor preserves addition in both variables by adjunction. -/
theorem bigJFixed_closed_additive (C : Type*) [Category* C] [Preadditive C]
    [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
    [HasZeroObject C] [HasBinaryBiproducts C] : MonoidalPreadditive C := by
  have hl (X : C) : (tensorLeft X).Additive := by
    have : (tensorLeft X).IsLeftAdjoint := (Closed.adj (X := X)).isLeftAdjoint
    have : (tensorLeft X).PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_preserves_initial_object
    have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft X)
    exact Functor.additive_of_preservesBinaryBiproducts _
  have hr (X : C) : (tensorRight X).Additive :=
    Functor.additive_of_iso (BraidedCategory.tensorLeftIsoTensorRight X)
  exact ⟨fun {X Y Z} => (tensorLeft X).map_zero Y Z,
    fun {X Y Z} => (tensorRight X).map_zero Y Z,
    fun {X _ _} f g => (tensorLeft X).map_add (f := f) (g := g),
    fun {X _ _} f g => (tensorRight X).map_add (f := f) (g := g)⟩

end HodgeAtoms.Stack
