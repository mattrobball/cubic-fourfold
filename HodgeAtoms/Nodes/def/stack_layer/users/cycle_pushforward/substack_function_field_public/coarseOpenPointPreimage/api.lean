module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage
import all HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarseOpenPointPreimage

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The coarse open point preimage is the inverse image of the range on presheaf points. -/
@[blueprint "coarse_open_point_preimage_eq_preimage"]
theorem coarseOpenPointPreimage_eq_preimage {F : StackInGroupoids.{u}} {M : SchemePresheaf.{u}}
    (π : F.toSchPseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} M)) {V : Scheme.{u}}
    (j : yoneda.obj V ⟶ M) :
    coarseOpenPointPreimage π j = coarseOpenPointMap π ⁻¹' Set.range (Points.map j) := rfl

end HodgeAtoms.Stack
