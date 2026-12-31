module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.closed_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed

/-! # The mixed map of a proper equivariant morphism is proper -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The base change of the map of action quotients along `c` is proper if the underlying map is. -/
@[blueprint "stack_action_mixed_map_along_proper"]
theorem isProperMorphismDMStacks_stackActionMixedQuotientMapAlong {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {C : StackOver S} (c : StackOver.Hom C (quotientStackOver G.X (Over.mk (𝟙 S))))
    (Y : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (hY : IsSeparatedDMFiniteType (StackOver.ofSlice Y.val Y.property.1 Y.property.2))
    (hMX : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (stackActionQuotientForget G X A) c))
    (hMY : IsSeparatedDMFiniteType (StackOver.twoFibreProduct (stackActionQuotientForget G Y D) c))
    (hj : IsProperMorphismDMStacks hX hY (coherentActionUnderlyingMap G X A Y D f)) :
    IsProperMorphismDMStacks hMX hMY (stackActionMixedQuotientMapAlong G X A c Y D f) := by
  obtain ⟨k, t, sq, hlift⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D f
  have hclosed := ((IsProperMorphismDMStacks.iff_stackPointsMap hX hY _).1 hj).2.2.2
  refine IsProperMorphismDMStacks.of_isClosedMap hMX hMY _ fun T t' => ?_
  exact isClosedMap_stackPointsMap_snd_of_locallyLiftable sq hlift
    (stackActionMixedQuotientMapAlong_isTwoCartesian G X A c Y D f) hclosed T t'

end HodgeAtoms.Stack
