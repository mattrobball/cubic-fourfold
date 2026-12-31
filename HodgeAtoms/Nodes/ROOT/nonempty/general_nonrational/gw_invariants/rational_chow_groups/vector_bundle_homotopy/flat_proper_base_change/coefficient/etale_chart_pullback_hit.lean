module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
public import HodgeAtoms.Nodes.def.stack_layer.representable_with
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_pullback_presentation_hit

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Point-hit step for `etale_chart_pullback_fixed_rep` and
`etale_chart_specialization_lift_pullback`: a representable étale chart
pulled back along a fixed field representative is represented, on an étale
presentation, by a scheme étale over the field spectrum hitting every
chart point over the representative's stack point. Route: representability
applied to the field representative (`pointTrans`) gives a representing
algebraic space with `HoldsViaSome @Etale` to the field spectrum; an étale
presentation of that space is the scheme, with projections to the chart
and to the field spectrum. A chart point over the stack point gives, over
a common field, a point of the representing space
(`pointedEtaleChartRefinementCommonFieldPoint`, `SpaceRep.pointOf`), and
the étale presentation is surjective on points, giving a point of the
scheme over it. Searched representable etale chart pullback field point
scheme etale hitting points, `SpaceRep.pointOf`, `EtaleAtlas.surjective`;
no packaged statement in this form was found, so it is proved here. Proved
via `etaleChart_pullback_presentation_hit` for the representing space from
representability. -/
@[blueprint "etale_chart_pullback_hit"]
theorem etaleChart_exists_pullback_hit {𝒱 : StackInGroupoids.{u}}
    {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) 𝒱)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (a₀ : StackFieldPoint 𝒱.toSchPseudofunctor) :
    ∃ (P : Scheme.{u}) (π : P ⟶ U) (s : P ⟶ a₀.S),
      Etale s ∧
      ∀ u : U, StackPoints.ofScheme a u = StackPoints.mk a₀ →
        ∃ p : P, π p = u := by
  obtain ⟨-, -, hrep⟩ := ha
  obtain ⟨R, hR⟩ := hrep a₀.S (pointTrans 𝒱.toSchPseudofunctor a₀.S a₀.x)
  obtain ⟨πet, hset⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  refine ⟨πet.U, yoneda.preimage (πet.a ≫ R.toSource),
    yoneda.preimage (πet.a ≫ R.toBase), hset, ?_⟩
  intro u hu
  obtain ⟨p, hp⟩ := etaleChart_pullback_presentation_hit a a₀ R πet u hu
  exact ⟨p, hp⟩

end HodgeAtoms.Stack
