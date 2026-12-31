module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.chart_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_index_resolution_nonempty
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.trivial_line_twist.nodal_universal

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry AlgebraicTopology.Singular
namespace HodgeAtoms
open Stack

/-- Realize the normal summands as Cartesian bundles of the prescribed
ranks and resolve their indices on one universal stable-map curve. -/
theorem bigJFixed_normal_bundle (F : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint F.over))
    {W : Finset ℤ} (V : W → FiniteLocallyFreeSheaf F.scheme) :
    ∃ (U : StableMapUniversalCurve F n β)
      (_ : ∀ α, StableMapIndexResolution U (stableMapDMRealization_dm F n β).1
        ((normalChartEtaleModule F.scheme).obj (V α).obj))
      (E : W → StackFiniteLocallyFreeModule (schemeStack F.scheme)),
    (∀ j x t, ((E j).pullback x).rank t = (V j).rank (genericPoint F.scheme)) ∧
    ∀ j, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale (E j)) ≅ (normalChartEtaleModule F.scheme).obj (V j).obj) := by
  obtain ⟨U,_⟩ := exists_stableMapUniversalCurve_nodal F n β
  let X := schemeStack F.scheme
  let N := fun j => (normalChartEtaleModule F.scheme).obj (V j).obj
  let r := fun j => (V j).rank (genericPoint F.scheme)
  let e := structureSheafComparison X
  let G := fun j => (SheafOfModules.restrictScalars e.inv).obj (N j)
  have hr (j) : EtaleModuleHasRank (G j) (r j) := by
    obtain ⟨q,hq,h⟩ := normalChartEtaleModule_frames_of_rank F.scheme (V j) (r j)
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp (isConstantRank_rank_genericPoint (V j)))
    obtain ⟨q',hq',h'⟩ := transport_rank_scalars e.symm (N j) (r j) q hq h
    exact EtaleModuleHasRank.intro q' hq' h'
  let R := fun j => Classical.choice (stableMapIndexResolution_nonempty U
    (stableMapDMRealization_dm F n β).1 (N j)
    (isFiniteLocallyFree_of_etaleModuleHasRank (X := X) (N j) (r j) (hr j)))
  choose E rank iso using fun j => stackFiniteLocallyFree_ofEtale_hasRank
    (schemeStack_isDeligneMumford F.scheme) (G j) (r j) (hr j)
  refine ⟨U,R,E,rank,fun j => ?_⟩
  obtain ⟨cancel,_⟩ := sheafOfModules_restrictScalars_cancel_iso e (N j)
  exact ⟨(SheafOfModules.restrictScalars e.hom).mapIso (Classical.choice (iso j)) ≪≫ cancel⟩
end HodgeAtoms
