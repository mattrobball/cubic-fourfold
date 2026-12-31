module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_pushforward_point_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

/-- If the image of a sieve under the chart functor covers the localized site over the chart,
then the original sieve covers the small étale site of the chart. -/
@[blueprint "etale_slice_forward_pushforward_reflects_covering"]
theorem sliceChartForwardPushforward_reflectsCovering {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ {Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
      {S : CategoryTheory.Sieve Q},
      S.functorPushforward (sliceChartFunctor hX U) ∈
          ((etaleTopology X.toSchPseudofunctor).over U) _ →
        S ∈ etaleTopology (ofAlgSpace U.V).toSchPseudofunctor _ := by
  intro Q S h
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro W f hf
    exact etaleSiteHom_isEtale X hX ((sliceChartFunctor hX U).map f).left
  · exact sliceChartForwardPushforward_pointSurjective hX U h

end HodgeAtoms.Stack
