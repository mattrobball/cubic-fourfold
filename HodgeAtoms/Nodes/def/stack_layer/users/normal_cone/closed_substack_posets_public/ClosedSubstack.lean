module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets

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


/-- Closed substacks of a stack in groupoids `Z`: saturated object properties `P` of `Z` (closed
under isomorphisms in every fibre and under restriction) whose full sub-pseudofunctor
`P.fullsubcategory` is an fppf stack and whose inclusion `P.ι` is a closed immersion of stacks. -/
@[blueprint "def.stack_layer.users.normal_cone.closed_substack_posets", ext]
structure ClosedSubstack (Z : StackInGroupoids.{u}) : Type (u + 1) where
  /-- The property cutting out this full substack in every fibre. -/
  objects : Z.toSchPseudofunctor.ObjectProperty
  /-- The property is invariant under isomorphism in each fibre. -/
  isClosedUnderIsomorphisms : objects.IsClosedUnderIsomorphisms
  /-- The property is preserved by restriction. -/
  isClosedUnderMapObj : objects.IsClosedUnderMapObj
  /-- The full sub-pseudofunctor is a stack for the fppf topology. -/
  isStack : letI := isClosedUnderMapObj; objects.fullsubcategory.IsStack Scheme.fppfTopology
  /-- The inclusion of the full substack is a closed immersion. -/
  isClosedImmersion : letI := isClosedUnderMapObj
    IsClosedImmersion (X := ⟨objects.fullsubcategory,
      objectProperty_fullsubcategory_isGroupoid Z objects, isStack⟩) (Y := Z) objects.ι

end HodgeAtoms.Stack
