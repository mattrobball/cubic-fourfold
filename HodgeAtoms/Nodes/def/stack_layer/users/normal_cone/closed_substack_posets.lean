module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Closed substacks as saturated object properties

For a stack in groupoids `Z` over all schemes, the closed substacks of `Z`: properties of objects
of `Z` (Mathlib's `Pseudofunctor.ObjectProperty`) closed under isomorphisms and restriction, whose
full sub-pseudofunctor is an fppf stack and whose inclusion is a closed immersion of stacks
(`def.chow.stack_closed_immersion`). They are ordered by implication of the predicates.
-/

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- The full sub-pseudofunctor of a stack in groupoids cut out by a property of objects closed
under restriction has groupoid fibres. -/
theorem objectProperty_fullsubcategory_isGroupoid (Z : StackInGroupoids.{u})
    (P : Z.toSchPseudofunctor.ObjectProperty) [P.IsClosedUnderMapObj] (T : Scheme.{u}) :
    IsGroupoid (P.fullsubcategory.obj (.mk (Opposite.op T))) := by
  change IsGroupoid (ObjectProperty.FullSubcategory (P.prop (.mk (Opposite.op T))))
  have := (ObjectProperty.fullyFaithfulι (P.prop (.mk (Opposite.op T)))).reflectsIsomorphisms
  exact isGroupoid_of_reflects_iso (P.prop (.mk (Opposite.op T))).ι


end HodgeAtoms.Stack
