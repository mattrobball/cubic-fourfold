module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

/-!
# The 2-fibre product of Deligne–Mumford stacks is Deligne–Mumford
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If the underlying stacks in groupoids of `X`, `Y`, and `Y'` are Deligne–Mumford,
then so is the underlying stack of the 2-fibre product of `f : X ⟶ Y` and `g : Y' ⟶ Y`
over `B`. The underlying product is the 2-fibre product of `f.left` and `g.left`. -/
@[blueprint "def.stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack_dm"]
theorem product_separated_dm_stack_dm {B : Scheme.{u}} {X Y Y' : StackOver B}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (hXdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack X.X)
    (hYdm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y.X)
    (hY'dm : dmFiniteTypeProperStacks.IsDeligneMumfordStack Y'.X) :
    dmFiniteTypeProperStacks.IsDeligneMumfordStack
      (StackOver.twoFibreProduct f g).X := by
  exact dmStackFibreProduct_isDeligneMumford f.left g.left hXdm hYdm hY'dm

end HodgeAtoms.Stack
