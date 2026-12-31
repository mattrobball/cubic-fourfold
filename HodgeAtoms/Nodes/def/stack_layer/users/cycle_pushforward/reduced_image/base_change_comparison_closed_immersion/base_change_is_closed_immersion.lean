module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The projection is a closed immersion in the same representable sense as `IsClosedImmersion`:
for every scheme `T → Z`, its base change is canonically the pullback of `i` along the composite
`T → Z → Y`. This argument applies to arbitrary stacks in groupoids. -/
@[blueprint "reduced_image.base_change_comparison_closed_immersion.base_change_is_closed_immersion"]
theorem twoFibreProductSnd_isClosedImmersion
    {X Y Z : StackInGroupoids.{u}} (i : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y) (hi : IsClosedImmersion i) :
    IsClosedImmersion (X := twoFibreProductStack i g) (Y := Z)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} i g) := by
  -- Representability with any base property passes to the second projection.
  exact twoFibreProductSnd_isRepresentableWith i g hi

end HodgeAtoms.Stack
