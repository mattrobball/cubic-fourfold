module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack
universe u
attribute [local instance] CategoryTheory.uliftCategory

/-- If the image of a sieve under the chart functor covers the localized site over the chart,
then each point of the chart is in the image of an arrow of the original sieve. -/
@[blueprint "etale_slice_forward_pushforward_point_surjective"]
theorem sliceChartForwardPushforward_pointSurjective {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    ∀ {Q : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor}
      {S : CategoryTheory.Sieve Q},
      S.functorPushforward (sliceChartFunctor hX U) ∈
          ((etaleTopology X.toSchPseudofunctor).over U) _ →
        ∀ x : Points Q.V.obj,
          ∃ (Q' : AlgebraicSpaceEtaleObject (ofAlgSpace U.V).toSchPseudofunctor)
            (f : Q' ⟶ Q),
            S f ∧ ∃ y : Points Q'.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x := by
  intro Q S h x
  rw [GrothendieckTopology.mem_over_iff] at h
  have h2 : Sieve.functorPushforward (Over.forget U) (S.functorPushforward (sliceChartFunctor hX U))
      ∈ etaleTopology X.toSchPseudofunctor (sliceChartObj U Q) := h
  have h' : Sieve.functorPushforward ((sliceChartFunctor hX U) ⋙ Over.forget U) S ∈
      etaleTopology X.toSchPseudofunctor (sliceChartObj U Q) :=
    (Sieve.functorPushforward_comp (sliceChartFunctor hX U) (Over.forget U) S).symm ▸ h2
  obtain ⟨Z, f, hf, y, hy⟩ := etaleTopology_pointSurj_of_mem X hX h' x
  obtain ⟨Q', g, s, hg, rfl⟩ := hf
  refine ⟨Q', g, hg, Points.map (EtaleSiteHom.φ s).hom y, ?_⟩
  have hcomp := pointsMap_comp (EtaleSiteHom.φ s).hom (EtaleSiteHom.φ g).hom y
  exact hcomp.symm.trans hy

end HodgeAtoms.Stack
