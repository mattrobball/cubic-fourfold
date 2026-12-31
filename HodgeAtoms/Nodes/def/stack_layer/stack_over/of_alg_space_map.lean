module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The map of stacks over the base induced by a map of algebraic spaces over
that base. Its underlying map is given by the map of representing sheaves. -/
@[blueprint "stack_over_of_alg_space_map"]
def StackOver.ofAlgSpaceMap {S : Scheme.{u}} {P Q : Over (AlgSpace.ofScheme.obj S)}
    (f : P ⟶ Q) : StackOver.Hom (StackOver.ofAlgSpace P) (StackOver.ofAlgSpace Q) := by
  refine StackOver.Hom.mk' (ofPresheafHom f.left.hom) ?_
  intro U x
  obtain ⟨⟨x⟩⟩ := x
  change Q.hom.hom.app (op U) (f.left.hom.app (op U) x) = P.hom.hom.app (op U) x
  exact congrArg (fun g : P.left ⟶ AlgSpace.ofScheme.obj S =>
    g.hom.app (op U) x) (Over.w f)

end HodgeAtoms.Stack
