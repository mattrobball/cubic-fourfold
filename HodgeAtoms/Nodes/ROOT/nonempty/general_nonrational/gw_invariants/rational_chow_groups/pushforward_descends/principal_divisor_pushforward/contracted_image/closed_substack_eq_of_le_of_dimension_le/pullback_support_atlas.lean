module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.pullback_support_atlas_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.closed_substack_eq_of_le_of_dimension_le.pullback_support_atlas_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- An étale atlas of a larger integral closed substack cuts out the smaller one as a closed
subset with its stored dimension. -/
@[blueprint "integralClosedSubstack_pullback_support_atlas"]
theorem integralClosedSubstack_pullback_support_atlas {B : Scheme.{u}}
    {Y : StackOver B} {A C : IntegralClosedSubstack Y} (hlt : A.W < C.W) :
    ∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) C.W.toStack)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p),
      ∃ (Z : Set U), IsClosed Z ∧ topologicalKrullDim (↑Z : Type u) = A.dimension ∧
        Z = (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹'
          Set.range A.W.pointsMap := by
  obtain ⟨U, p, hEt, hSurj⟩ := C.etaleAtlas_exists
  refine ⟨U, p, hEt, hSurj,
    (StackPoints.ofScheme (p.vcomp (C.W.inclusionOver Y).left)) ⁻¹'
      Set.range A.W.pointsMap,
    integralClosedSubstack_pullback_support_atlas_closed hlt U p hEt hSurj,
    integralClosedSubstack_pullback_support_atlas_dimension hlt U p hEt hSurj, rfl⟩

end HodgeAtoms.Stack
