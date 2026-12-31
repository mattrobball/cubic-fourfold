module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks `φ : G ⟶ Y` all of whose objects lie in a closed substack `V` of `Y`, as a
morphism `G ⟶ V`: on each fibre it is `φ` with values in the full subcategory `V`. -/
@[blueprint "reduced_image.lift"]
def ClosedSubstack.lift {G Y : StackInGroupoids.{u}} (V : ClosedSubstack Y)
    (φ : StackInGroupoids.Hom G Y)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      V.objects.prop T ((φ.app T).toFunctor.obj w)) :
    StackInGroupoids.Hom G V.toStack :=
  letI : (V.objects : Y.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    V.isClosedUnderMapObj
  IntegralSubstack.fullSubstackLift V.objects V.isStack φ h



end HodgeAtoms.Stack
