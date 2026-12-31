module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- The centre markings have Cartesian cotangent lines whose pullbacks to any test
of the stable map stack have rank one. -/
theorem bigJFixed_centre_lines {F : SmoothProjectiveComplexVariety} {n : ℕ}
    {d : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint F.over)}
    {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (xc : StackOver.Hom Q (stableMapDMRealization F n d)) :
    ∃ E₀ : Fin n → StackFiniteLocallyFreeModule Q.X,
      (∃ L : Fin n → StackFiniteLocallyFreeModule (stableMapDMRealization F n d).X,
        (∀ j, Nonempty (stackFiniteLocallyFree_toEtale (L j) ≅ stableMapPsiPowerCotangentModule F n d
          (stableMapDMRealization_dm F n d).1
          (chosenStableMapMarkedCotangentPresentation F n d (stableMapDMRealization_dm F n d).1) j)) ∧
        (∀ j, E₀ j = stackFiniteLocallyFree_pullback xc.left (L j))) ∧
      ∀ j x t, ((E₀ j).pullback x).rank t = 1 := by
  choose L rank iso using fun j : Fin n =>
    stackFiniteLocallyFree_ofEtale_rank_one (stableMapDMRealization_dm F n d).1
      (stableMapPsiPowerCotangentModule F n d (stableMapDMRealization_dm F n d).1
        (chosenStableMapMarkedCotangentPresentation F n d (stableMapDMRealization_dm F n d).1) j)
  exact ⟨fun j => stackFiniteLocallyFree_pullback xc.left (L j), ⟨L,iso,fun _ => rfl⟩,
    fun j => stackFiniteLocallyFree_pullback_rank xc.left (L j) 1 (rank j)⟩

end HodgeAtoms.Stack
