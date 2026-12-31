module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category

/-! # An algebraic space as a stack

The stack in setoids of an algebraic space (TauCeti's `Spaces.AlgSpace`, any universe): the
stack of its underlying fppf sheaf of sets.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The stack in setoids of an algebraic space `A`: the discrete stack `T ↦ A(T)` of its
underlying presheaf of sets, an fppf sheaf because `A` is an algebraic space. -/
@[blueprint "def.stack_layer.of_alg_space"]
abbrev ofAlgSpace (A : AlgSpace.{u}) : StackInGroupoids.{u} :=
  TauCeti.AlgebraicGeometry.StackInGroupoids.ofSheaf ⟨AlgSpace.toPresheaf.obj A, A.property.isSheaf⟩

example (S : Scheme.{u}) : ofAlgSpace (AlgSpace.ofScheme.obj S) = schemeStack S := rfl

end HodgeAtoms.Stack
