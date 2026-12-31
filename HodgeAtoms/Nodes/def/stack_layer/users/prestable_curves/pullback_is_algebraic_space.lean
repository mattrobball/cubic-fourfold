module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-! # The fibre product of algebraic spaces with a scheme over an algebraic space -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For algebraic spaces `X` and `Y` (presheaves of sets on all schemes), a morphism
`f : X ⟶ Y`, a scheme `T` and a morphism `g : h_T ⟶ Y`, the fibre product presheaf
`X ×_Y h_T` is an algebraic space. -/
@[blueprint "def.stack_layer.users.prestable_curves.pullback_is_algebraic_space"]
theorem pullback_is_algebraic_space {X Y : SchemePresheaf.{u}}
    (hX : IsAlgebraicSpace X) (hY : IsAlgebraicSpace Y)
    (f : X ⟶ Y) (T : Scheme.{u}) (g : yoneda.obj T ⟶ Y) :
    IsAlgebraicSpace (pullback f g) :=
  isAlgebraicSpace_pullback f g hX (IsAlgebraicSpace.yoneda_obj T) hY

end HodgeAtoms.Stack
