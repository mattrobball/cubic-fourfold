module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

/-!
# The quotient stack `[P/G]` as a stack over the base

For a group scheme `G` affine over a scheme `S` acting on a scheme `P` over `S`, the quotient stack
`[P/G]`, born over `S` as the slice quotient stack `quotientSlice G P`, bundled as a stack over `S`
through `StackOver.ofSlice`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

universe u

namespace HodgeAtoms.Stack

open QuotientStack

/-- The quotient stack `[P/G]` of a group scheme `G` affine over `S` acting on `P` over `S`, as a
stack over `S`: the slice extension of `quotientSlice G P` with its structure map to `h_S`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.quotient_stack_over"]
def quotientStackOver {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P]
    [IsAffineHom G.hom] : StackOver S :=
  StackOver.ofSlice (quotientSlice G P)
    (fun U => by
      change IsGroupoid (QuotientStackObj G P U.unop)
      infer_instance)
    (private_decl% (quotientSlice_isStack G P))

/-- The underlying pseudofunctor of `quotientStackOver G P` is the quotient stack
`quotientStack G P` of the layer. -/
example {S : Scheme.{u}} (G P : Over S) [GrpObj G] [ModObj G P] [IsAffineHom G.hom] :
    (quotientStackOver G P).X.toSchPseudofunctor = quotientStack G P := rfl

end HodgeAtoms.Stack
