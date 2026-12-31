module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_pushforward_preserves_covering
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_pushforward_reflects_covering
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack `X` and étale chart `U = (V, v)`, a sieve on the small étale site
of `V` is covering for the small étale topology on `V` iff its image under the canonical functor
to the slice is covering in the localized topology on the slice. -/
@[blueprint "etale_slice_forward_pushforward"]
theorem sliceChartForwardPushforward {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ {Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
      {S : CategoryTheory.Sieve Q}, S.functorPushforward (sliceChartFunctor hX U) ∈
      ((etaleTopology X.toSchPseudofunctor).over U) _ ↔
        S ∈ etaleTopology (ofAlgSpace U.V).toSchPseudofunctor _ := by
  intro Q S
  exact ⟨sliceChartForwardPushforward_reflectsCovering hX U,
    sliceChartForwardPushforward_preservesCovering hX U⟩

end HodgeAtoms.Stack
