module

public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The morphism on discrete stacks induced by a map of algebraic spaces. -/
def algebraicSpaceStackMap {V W : AlgSpace.{u}} (f : V ⟶ W) :
    StackInGroupoids.Hom (ofAlgSpace V) (ofAlgSpace W) :=
  CategoryTheory.Pseudofunctor.ofPresheafMap f.hom


end HodgeAtoms.Stack
