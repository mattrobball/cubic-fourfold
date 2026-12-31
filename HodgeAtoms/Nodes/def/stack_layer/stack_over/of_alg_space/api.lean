module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.toOver
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import all HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The underlying stack of an algebraic space over `S`, viewed as a stack over `S`. -/
theorem StackOver.ofAlgSpace_toOver_left {S : Scheme.{u}}
    (A : Over (AlgSpace.ofScheme.obj S)) :
    (StackOver.toOver (StackOver.ofAlgSpace A)).left = HodgeAtoms.Stack.ofAlgSpace A.left := by
  rfl

/-- The structure map of an algebraic-space stack is evaluation of the
algebraic space's structure morphism on the underlying section. -/
theorem StackOver.ofAlgSpace_str {S T : Scheme.{u}}
    (A : Over (AlgSpace.ofScheme.obj S))
    (x : (HodgeAtoms.Stack.ofAlgSpace A.left).toSchPseudofunctor.obj (.mk (Opposite.op T))) :
    (StackOver.ofAlgSpace A).str x = A.hom.hom.app (Opposite.op T) (pt A.left.obj x) := by
  rfl

end HodgeAtoms.Stack
