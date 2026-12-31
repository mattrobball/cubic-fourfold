module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_inverse_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor

public section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

universe u

/-- For a Deligne-Mumford stack `X` and an étale chart `U`, the forgetful functor
from the slice of the small étale site of `X` over `U` to the small étale site of
the algebraic space of `U` is continuous: the chart functor into the slice is a
dense subsite, hence cocontinuous, and its quasi-inverse is therefore continuous. -/
theorem sliceForget_isContinuous {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sliceForgetFunctor hX U).IsContinuous
      ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor) := by
  obtain ⟨η, ε, -⟩ := sliceSiteInverse hX U
  let eSlice : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor ≌ Over U :=
    CategoryTheory.Equivalence.mk (sliceChartFunctor hX U) (sliceForgetFunctor hX U) η.symm ε
  have hdense : (sliceChartFunctor hX U).IsDenseSubsite
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      ((etaleTopology X.toSchPseudofunctor).over U) := sliceChartDense hX U
  have hcoco : eSlice.functor.IsCocontinuous
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor)
      ((etaleTopology X.toSchPseudofunctor).over U) :=
    inferInstanceAs ((sliceChartFunctor hX U).IsCocontinuous _ _)
  have hcont : eSlice.inverse.IsContinuous
      ((etaleTopology X.toSchPseudofunctor).over U)
      (etaleTopology (ofAlgSpace U.V).toSchPseudofunctor) :=
    eSlice.toAdjunction.isContinuous_of_isCocontinuous _ _
  exact hcont

end HodgeAtoms.Stack
