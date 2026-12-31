module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme `S` is the spectrum of a field: there is a commutative ring `K` (in the universe of
`S`) that is a field, and an isomorphism of schemes `S ≅ Spec K`. -/
@[blueprint "def.stack_layer.spec_of_field"]
def IsSpecOfField (S : Scheme.{u}) : Prop :=
  ∃ K : CommRingCat.{u}, IsField K ∧ Nonempty (S ≅ Spec K)

end HodgeAtoms.Stack
