module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

/-!
# The 2-fibre product of stacks in groupoids

For stacks in groupoids `X`, `Y`, `Z` on all schemes and morphisms `f : X ⟶ Y`, `g : Z ⟶ Y`, the
2-fibre product `X ×_Y Z` (`TauCeti.Stack.twoFiberProduct f g`) as a stack in groupoids.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product `X ×_Y Z` of morphisms `f : X ⟶ Y`, `g : Z ⟶ Y` of stacks in groupoids,
as a stack in groupoids: the pseudofunctor `TauCeti.Stack.twoFiberProduct f g` (fibre over `T`: the categorical
pullback `X(T) ×_{Y(T)} Z(T)`), a groupoid in each fibre (`twoFibreProduct_isGroupoid`) and an
fppf stack (`twoFibreProduct_isStack`). -/
@[blueprint "def.stack_layer.users.cycle_pushforward.two_fibre_product_stack"]
def twoFibreProductStack {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y) : StackInGroupoids.{u} :=
  StackInGroupoids.twoFiberProduct f g

end HodgeAtoms.Stack
