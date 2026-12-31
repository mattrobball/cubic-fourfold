module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.virtual_retract.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_data
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.hasRanks
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.rank_partition
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_rank
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.dualModules
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.cycle.connected_ranks
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_module_pullback_rank

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory



local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] smallEtaleHasDerivedCategory

/-- The rank of each moving weight submodule equals the rank of the corresponding bundle realizing its dual on the small étale site. -/
theorem fixedWeightRankOfDual
    (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    [ConnectedSpace (StackPoints (Base(G)).X)]
    (M : DifferentialStackModules (Base(G)).X)
    (hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing (Base(G)).X.toSchPseudofunctor)) M)
    (hQ : _) (l : _) (N : MovingWeightBundlePresentation 1 G hG.1 M hQ l) :
    ∀ χ (hχ : χ ∈ N.characters), EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).obj
        (moduleWeightSubsheaf 1 G hG.1 M hQ l (Multiplicative.ofAdd χ))) (N.rank ⟨χ, hχ⟩) := by
  intro χ hχ
  have hpt : Nonempty (GeometricPoint (Base(G)).X) := by
    by_contra h
    exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint _ h).false (Classical.arbitrary _)
  obtain ⟨ρ, hρ⟩ := exists_etaleModuleHasRank_of_connected hG.1
    (moduleWeightSubsheaf 1 G hG.1 M hQ l (Multiplicative.ofAdd χ))
    (((splitTorus_moduleWeightProjectors 1 G hG.1).2.2.2.2.2.1 M hM hQ l).1 _)
  obtain ⟨q, hq, hr⟩ := hρ.exists_frames
  obtain ⟨q₁, hq₁, hr₁⟩ := rankData_of_restrictScalars_cancel
    (structureSheafComparison (Base(G)).X) _ ρ q hq hr
  obtain ⟨q₂, hq₂, hr₂⟩ := dual_localGeneratorsData _ q₁ hq₁ hr₁
  obtain ⟨q₃, hq₃, hr₃⟩ := transport_rank_scalars (structureSheafComparison (Base(G)).X).symm _ ρ
    q₂ hq₂ hr₂
  obtain ⟨e, -⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison (Base(G)).X).symm (stackFiniteLocallyFree_toEtale (N.bundle ⟨χ, hχ⟩))
  have h := etaleModuleHasRank_eq hG.1 hpt _ (EtaleModuleHasRank.intro q₃ hq₃ hr₃)
    (etaleModuleHasRank_of_iso (e.symm ≪≫
      (SheafOfModules.restrictScalars (structureSheafComparison (Base(G)).X).inv).mapIso
        (N.realization ⟨χ, hχ⟩))
      (stackFiniteLocallyFree_toEtale_hasRank hG.1 _ _ (N.hasRank ⟨χ, hχ⟩)))
  exact h ▸ hρ

end HodgeAtoms
