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





/-- The function field `κ(W)` of an integral closed substack `W` of a stack `X` over a
separated Noetherian scheme `S`: the function field of the integral scheme `V` selected by
`selectedCoarseDenseAffineOpen` (a dense open affine of the chosen coarse space of `W`). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field"]
def substackFunctionField {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S]
    [IsLocallyNoetherian S] (X : StackOver S)
    (W : IntegralClosedSubstack X) : CommRingCat.{u} := by
  rcases selectedCoarseDenseAffineOpen X W with
    ⟨M, π_W, V, j, hDM, hSep, hFT, hCoarse, ⟨hV, hj, hd⟩⟩
  letI : IsIntegral V := hV.2.2
  exact V.functionField



section CoarsePairGerm



end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
