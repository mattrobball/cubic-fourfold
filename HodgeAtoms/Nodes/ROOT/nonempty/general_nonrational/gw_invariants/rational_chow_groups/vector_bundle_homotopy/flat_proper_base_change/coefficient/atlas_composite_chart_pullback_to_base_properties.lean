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

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_lft
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_qs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_to_base_qc

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The projection of an algebraic-space representation of the composite
pullback is locally of finite type, quasi-separated and quasi-compact
over the chart: the composite `aH ≫ q`, with `H` affine, is separated,
quasi-compact and of finite type over `V` (properness of `q` in the atlas
sense, clause 2 of `IsProperMorphismDMStacks`, and intrinsic relative
quasi-compactness), and these properties read on some étale presentation
of the representing algebraic space, whose atlas scheme maps to `H` and
to `U_V0` compatibly. Step 1b of
`atlas_composite_chart_pullback_spread_scheme_rep`. -/
@[blueprint "atlas_composite_chart_pullback_to_base_properties"]
theorem atlasCompositeChartPullbackToBaseProperties {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (H : Scheme.{u}) (hHaff : IsAffine H)
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (U_V0 : Scheme.{u})
    (aV0 : StackInGroupoids.Hom (schemeStack U_V0) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV0) :
    HoldsViaSome @LocallyOfFiniteType R.toBase ∧
    HoldsViaSome @QuasiSeparated R.toBase ∧
    HoldsViaSome @QuasiCompact R.toBase := by
  exact ⟨atlasCompositeChartPullbackToBaseLft W V q hq H hHaff aH haH U_V0 aV0 R,
    atlasCompositeChartPullbackToBaseQs W V q hq H hHaff aH haH U_V0 aV0 R,
    atlasCompositeChartPullbackToBaseQc W V q hq H hHaff aH haH U_V0 aV0 R⟩

end HodgeAtoms.Stack
