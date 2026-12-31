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
the small étale site of `V` to the slice of the small étale site of `X` over `U` is locally faithful
for the small étale topology on `V` and the localized topology on the slice. -/
@[blueprint "etale_slice_forward_locally_faithful"]
theorem sliceChartForwardLocallyFaithful {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    (sliceChartFunctor hX U).IsLocallyFaithful ((etaleTopology X.toSchPseudofunctor).over U) := by
  have hfaithful : (sliceChartFunctor hX U).Faithful := by
    refine ⟨?_⟩
    intro Q R f g hfg
    obtain ⟨η, _, _⟩ := sliceSiteInverse hX U
    have hcomp := congrArg (fun k => (sliceForgetFunctor hX U).map k) hfg
    have hnat_f := η.hom.naturality f
    have hnat_g := η.hom.naturality g
    apply (cancel_epi (η.hom.app Q)).1
    calc
      η.hom.app Q ≫ f =
          (sliceForgetFunctor hX U).map ((sliceChartFunctor hX U).map f) ≫
            η.hom.app R := hnat_f.symm
      _ = (sliceForgetFunctor hX U).map ((sliceChartFunctor hX U).map g) ≫
            η.hom.app R := by rw [hcomp]
      _ = η.hom.app Q ≫ g := hnat_g
  letI : (sliceChartFunctor hX U).Faithful := hfaithful
  exact inferInstance

end HodgeAtoms.Stack
