module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The support preimage on an étale atlas of a larger integral closed substack is closed. -/
@[blueprint "integralClosedSubstack_pullback_support_atlas_closed"]
theorem integralClosedSubstack_pullback_support_atlas_closed {B : Scheme.{u}}
    {Y : StackOver B} {A C : IntegralClosedSubstack Y} (hlt : A.W < C.W)
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
    (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    IsClosed ((StackPoints.ofScheme
      (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹' Set.range A.W.pointsMap) := by
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  have hclosed : IsClosed (Set.range A.W.pointsMap) := A.W.pointsMap_isClosed_range
  have hcont : Continuous (StackPoints.ofScheme
      (p.vcomp (C.W.inclusionOver Y).left)) := by
    refine continuous_iSup_rng (i := U)
      (continuous_iSup_rng (i := p.vcomp (C.W.inclusionOver Y).left)
        continuous_coinduced_rng)
  exact hclosed.preimage hcont

end HodgeAtoms.Stack
