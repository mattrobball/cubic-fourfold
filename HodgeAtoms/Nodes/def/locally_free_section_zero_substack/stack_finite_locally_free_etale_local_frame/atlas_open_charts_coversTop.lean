module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_open_refinement
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale charts cut out of an étale atlas `p₀ : h_{U₀} ⟶ Y` by an open cover of `U₀` cover
the small étale site of `Y`. -/
@[blueprint "def.locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop"]
theorem atlas_open_charts_coversTop {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (U₀ : Scheme.{u}) (p₀ : StackInGroupoids.Hom (schemeStack U₀) Y)
    (hEt₀ : IsRepresentableWith (HoldsViaSome @Etale) p₀)
    (hSurj₀ : IsRepresentableWith (HoldsViaSome @Surjective) p₀)
    (J : Type (u + 1)) (W : J → Scheme.{u}) (f : ∀ j, W j ⟶ U₀)
    (hf : ∀ j, IsOpenImmersion (f j))
    (hcov : ∀ t : U₀, ∃ j, ∃ w : W j, f j w = t) :
    (etaleTopology Y.toSchPseudofunctor).CoversTop
      (fun j : J => atlasOpenChart U₀ p₀ hEt₀ (W j) (f j) (hf j)) := by
  intro X
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro Z g hg
    exact etaleSiteHom_isEtale Y hY g
  · intro x
    obtain ⟨Z, fQ, fA, z, hz⟩ := atlasOpenChart_site_point_lift
      (atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
      (atlasOpenChart_full_surjective U₀ p₀ hEt₀ hSurj₀) X x
    obtain ⟨j, Z', e, k, z', hz'⟩ :=
      atlasOpenChart_openRefinement U₀ p₀ hEt₀ J W f hf hcov Z fA z
    refine ⟨Z', e ≫ fQ, ?_, ⟨z', ?_⟩⟩
    · exact ⟨j, ⟨k⟩⟩
    · change Points.map ((EtaleSiteHom.φ e).hom ≫ (EtaleSiteHom.φ fQ).hom) z' = x
      rw [pointsMap_comp, hz', hz]

end HodgeAtoms.Stack
