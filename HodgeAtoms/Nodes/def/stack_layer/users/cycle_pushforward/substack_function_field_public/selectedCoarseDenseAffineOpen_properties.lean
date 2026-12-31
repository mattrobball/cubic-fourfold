module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory




/-- The scheme `V` selected by `selectedCoarseDenseAffineOpen` is affine, nonempty and
integral. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_dense_affine_open_properties"]
theorem selectedCoarseDenseAffineOpen_properties {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S) (W : IntegralClosedSubstack X) :
    IsAffine (selectedCoarseDenseAffineOpen X W).2.2.1 ∧
      Nonempty (selectedCoarseDenseAffineOpen X W).2.2.1 ∧
      IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
  (selectedCoarseDenseAffineOpen X W).2.2.2.2.2.2.2.2.1




section CoarsePairGerm



end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
