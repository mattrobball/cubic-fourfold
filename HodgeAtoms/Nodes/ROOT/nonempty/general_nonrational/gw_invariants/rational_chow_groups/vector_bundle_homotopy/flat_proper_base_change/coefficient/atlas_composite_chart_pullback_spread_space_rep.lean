module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The 2-fibre product of the composite `aH ≫ q` with the chart
`aV0 : U_V0 ⟶ V` is represented by an algebraic space, on the whole of
`U_V0` with no shrinking: both legs come from schemes, and every morphism
from a scheme stack to a Deligne-Mumford stack is representable by
algebraic spaces (`scheme_to_DMStack_representable`, applied to the
DM stack `V`), so evaluating at the test object `aV0` gives the
representation. No inertia spreading is needed in the composite case.
Step 1a of `atlas_composite_chart_pullback_spread_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_spread_space_rep"]
theorem atlasCompositeChartPullbackSpreadSpaceRep {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U_V0 : Scheme.{u})
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack) :
    Nonempty (SpaceRep (aH.vcomp q.left) aV0) := by
  obtain ⟨R, -⟩ := (isRepresentableWith_iff (aH.vcomp q.left)).mp
    (scheme_to_DMStack_representable
      (closedSubstack_inherits_stack_properties X V).1 H (aH.vcomp q.left))
    |>.2.2 U_V0 aV0
  exact ⟨R⟩

end HodgeAtoms.Stack
