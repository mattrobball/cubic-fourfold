module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

/-!
# Pullback of rational functions along a morphism of stacks

Stack-level analogue of the scheme pullback
`TauCeti.AlgebraicGeometry.Scheme.Hom.functionFieldMap` for a
morphism `g : T ⟶ S` between stacks over a base: a ring homomorphism
`ψ : κ(W) ⟶ κ(Z)` of function fields is the pullback along `g` when it is read on
a common dominant chart into the selected coarse dense affine opens, exactly as
`NormalizationFieldMapCompatible` reads an isomorphism. This is supplied chart
data only (a predicate, not a constructed map).
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Let `S` and `T` be stacks over a separated Noetherian scheme `B`, `W` and `Z`
integral closed substacks of `S` and `T`, `g : T ⟶ W` a morphism over `B` and
`ψ : κ(W) ⟶ κ(Z)` a ring homomorphism of their function fields. `ψ` is the
pullback of rational functions along `g` if there are a morphism
`c : M_Z ⟶ M_W` over `B` of the selected coarse spaces such that `π_Z` followed
by `c` is isomorphic to the inclusion `Z ⟶ T` followed by `g` and `π_W`, and a
scheme `U` with an open immersion `i : U ⟶ V_Z` of dense range and a morphism
`j : U ⟶ V_W` into the selected dense affine opens, with `c ∘ j_Z ∘ i = j_W ∘ j`,
`U` integral, `i` and `j` dominant, and `i^* (ψ x) = j^* x` for every
`x ∈ κ(W)`, where `i^*` and `j^*` are the scheme pullbacks
`TauCeti.AlgebraicGeometry.Scheme.Hom.functionFieldMap`. -/
@[blueprint "def.stack_layer.users.concepts.stack_function_field_pullback"]
def StackFunctionFieldPullback {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B]
    [IsLocallyNoetherian B] (S T : StackOver B)
    (W : IntegralClosedSubstack S) (Z : IntegralClosedSubstack T)
    (g : StackOver.Hom T (W.W.toStackOver S))
    (ψ : substackFunctionField S W →+* substackFunctionField T Z) : Prop :=
  SubstackFunctionFieldPullback S T W Z
    (show (Z.W.toStackOver T).toOver ⟶ (W.W.toStackOver S).toOver from
      ClosedSubstack.inclusionOver T Z.W ≫ g) ψ

end HodgeAtoms.Stack.IntegralSubstack
