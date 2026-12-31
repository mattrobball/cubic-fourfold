module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map

import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The underlying strong transformation of the stack morphism induced by a morphism of
algebraic spaces over a base is the strong transformation induced by the underlying
morphism of representing presheaves. -/
theorem StackOver.ofAlgSpaceMap_left {S : Scheme.{u}}
    {P Q : Over (AlgSpace.ofScheme.obj S)} (f : P ⟶ Q) :
    (StackOver.ofAlgSpaceMap f).left = HodgeAtoms.Stack.ofPresheafHom f.left.hom := by
  rfl

end HodgeAtoms.Stack
