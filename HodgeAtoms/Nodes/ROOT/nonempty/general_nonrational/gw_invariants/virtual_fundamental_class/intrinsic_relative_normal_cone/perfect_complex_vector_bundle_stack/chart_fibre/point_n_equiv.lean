module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Category.ULift
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
public import TauCeti.CategoryTheory.FiberedCategory.FiberedInGroupoids
public import StacksFrontier.CategoryTheory.FiberedCategory.FiberedInGroupoidsPseudofunctor
public import StacksFrontier.CategoryTheory.Sites.Gerbe.Localization
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack

/-!
# The equivalence `N` at the chart point

For a pseudofunctor `F` of groupoids on schemes over `S`, a map `cW : W ⟶ S` and an object
`yW` of `F` over `Over.mk cW`, the functor from the slice of the total category of `F` over
the chart point to schemes over `W`, obtained by postcomposing with the projection and then
forgetting the iterated slice, is an equivalence of categories.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The functor `N` at the chart point is an equivalence of categories. -/
theorem chartPoint_overPost_iteratedSlice_isEquivalence
    {S W : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (cW : W ⟶ S) (yW : F.obj ⟨op (Over.mk cW)⟩) :
    ((Over.post (X := (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
        (Pseudofunctor.CoGrothendieck.forget F)) ⋙
      (Over.mk cW).iteratedSliceForward).IsEquivalence := by
  haveI : ∀ U : Over S, IsGroupoid (F.obj ⟨op U⟩) := fun U => hF (op U)
  have hfib : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget F) :=
    (Stacks.CategoryTheory.Functor.isFiberedInGroupoids_iff_and_isStronglyCartesian_and_isGroupoid
      (Pseudofunctor.CoGrothendieck.forget F)).1.2
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).1 inferInstance)
  have hpost : (Over.post (X := (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
      (Pseudofunctor.CoGrothendieck.forget F)).IsEquivalence :=
    hfib.isEquivalence_overPost _
  have hiter : ((Over.mk cW).iteratedSliceForward).IsEquivalence := by
    rw [← CategoryTheory.Over.iteratedSliceEquiv_functor (Over.mk cW)]
    exact CategoryTheory.Equivalence.isEquivalence_functor _
  exact @Functor.isEquivalence_trans _ _ _ _ _ _
    (Over.post (X := (⟨Over.mk cW, yW⟩ : F.CoGrothendieck))
      (Pseudofunctor.CoGrothendieck.forget F))
    (Over.mk cW).iteratedSliceForward hpost hiter

end HodgeAtoms.Stack
