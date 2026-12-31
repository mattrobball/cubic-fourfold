module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

/-! # An algebraic space over `S` as a stack over `S` -/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- An algebraic space `A` over a scheme `S` (an object of the slice of TauCeti's category of
algebraic spaces over `S`) as a stack over `S`: the stack of `A` (the discrete stack of its
underlying fppf sheaf), with the morphism to `h_S` induced by the structure map `A ⟶ S` on
discrete stacks. -/
@[blueprint "def.stack_layer.stack_over.of_alg_space"]
def StackOver.ofAlgSpace {S : Scheme.{u}} (A : Over (AlgSpace.ofScheme.obj S)) : StackOver S where
  X := HodgeAtoms.Stack.ofAlgSpace A.left
  toBase := HodgeAtoms.Stack.ofPresheafHom A.hom.hom

end HodgeAtoms.Stack
