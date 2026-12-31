module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory
/-- For a Deligne–Mumford stack `X` and étale chart `U = (V, v)`, the canonical functor from
the small étale site of `V` to the slice of the small étale site of `X` over `U` is locally full
for the localized small étale topology on the slice. -/
@[blueprint "etale_slice_forward_locally_full"]
theorem sliceChartForwardLocallyFull {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sliceChartFunctor hX U).IsLocallyFull ((etaleTopology X.toSchPseudofunctor).over U) := by
  obtain ⟨η, ε, _, _⟩ := sliceSiteInverse hX U
  let F := sliceChartFunctor hX U
  let G := sliceForgetFunctor hX U
  haveI : G.Faithful := Functor.Faithful.of_comp_iso ε
  have hFG : (F ⋙ G).FullyFaithful := (Functor.FullyFaithful.id _).ofIso η.symm
  have hF : F.FullyFaithful := Functor.FullyFaithful.ofCompFaithful hFG
  letI : F.Full := ⟨hF.map_surjective⟩
  infer_instance

end HodgeAtoms.Stack
