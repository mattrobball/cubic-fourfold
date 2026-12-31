module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.zariski_restriction
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_etale_chart_pullback_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_counit_is_iso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.ringed_topos_pullback_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.slice_transport_qc
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_full_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_qc_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_functors_are_inverse
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.RestrictScalarsEquivalence
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeColimits
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackULift
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.UniverseLiftExact
import StacksFrontier.AlgebraicGeometry.StalkFreeBridge.StalkFree
import StacksFrontier.AlgebraicGeometry.Simplicial.ZariskiCoversTop
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_pullback_has_rank_of_chart_restriction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_over_chart

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite HodgeAtoms.SchemeEtaleZariski
  _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Frames from chart restrictions: a quasi-coherent sheaf of modules `G` on the small étale site
of a Deligne–Mumford stack `Y` whose Zariski restriction to every representable étale chart
`U → Y` is (after the universe lift) a finite locally free module of constant rank `ρ` on `U`
has étale module rank `ρ`, that is, rank-`ρ` frames on an étale cover of the terminal sheaf. -/
@[blueprint "etale_module_has_rank_of_chart_restrictions"]
theorem etaleModuleHasRank_of_chartRestrictions
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (G : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)) (ρ : ℕ)
    (hG : SheafOfModules.isQuasicoherent (structureSheaf Y.toSchPseudofunctor) G)
    (hchart : ∀ (U : Scheme.{u})
        (u : (schemeStack U).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor)
        (hu : IsRepresentableWith (HoldsViaSome @Etale) u),
        ∃ (GU : FiniteLocallyFreeSheaf U),
          (∀ p : U, GU.rank p = ρ) ∧
          Nonempty (Stacks.SheafOfModules.uliftFunctor.{u, u, u, u, u + 1}.obj GU.obj ≅
            (zariskiRestriction Y.toSchPseudofunctor U u hu).obj G)) :
    EtaleModuleHasRank G ρ := by
  classical
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hY.exists_etale_atlas
  obtain ⟨GU, hGUrank, hGU⟩ := hchart U₀ p₀ hEt₀
  obtain ⟨qE, hqE, hrankE⟩ :=
    etalePullback_hasRank_of_chartRestriction hY G ρ hG p₀ hEt₀ GU hGUrank hGU
  obtain ⟨qZ, hqZ, hrankZ⟩ :=
    etaleModuleHasRank_over_chart hY G ρ hG p₀ hEt₀ qE hqE hrankE
  let Z₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj U₀,
      v := (show (ofAlgSpace (AlgSpace.ofScheme.obj U₀)).toSchPseudofunctor.StrongTrans
        Y.toSchPseudofunctor from p₀), isEtale := hEt₀ }
  have homAZ0 : atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance) ⟶ Z₀ :=
    atlasOpenChart_id_hom U₀ p₀ hEt₀
  have hcov : (etaleTopology Y.toSchPseudofunctor).CoversTop (fun _ : ULift.{u + 1} Unit => Z₀) := by
    intro Q
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _
      exact etaleSiteHom_isEtale Y hY f
    · intro xpt
      obtain ⟨Z, fQ, fA, z, hz⟩ := atlasOpenChart_site_point_lift
        (atlasOpenChart U₀ p₀ hEt₀ U₀ (𝟙 U₀) (by infer_instance))
        (atlasOpenChart_full_surjective U₀ p₀ hEt₀ hSurj₀) Q xpt
      exact ⟨Z, fQ, ⟨ULift.up (), ⟨fA ≫ homAZ0⟩⟩, z, hz⟩
  haveI : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      HasSheafify ((etaleTopology Y.toSchPseudofunctor).over X) AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  haveI : ∀ X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ((etaleTopology Y.toSchPseudofunctor).over X).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X => by infer_instance
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      HasSheafify (((etaleTopology Y.toSchPseudofunctor).over X).over W)
        AddCommGrpCat.{u + 1} :=
    fun X W => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  haveI : ∀ (X : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over X),
      (((etaleTopology Y.toSchPseudofunctor).over X).over W).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1} :=
    fun X W => by infer_instance
  haveI : ∀ _ : ULift.{u + 1} Unit, ((fun _ : ULift.{u + 1} Unit => qZ) _).IsLocallyFreeData :=
    fun _ => hqZ
  refine EtaleModuleHasRank.intro
    (SheafOfModules.LocalGeneratorsData.bind (fun _ : ULift.{u + 1} Unit => Z₀) hcov
      (fun _ => qZ)) inferInstance ?_
  intro i
  have hgenI : ((SheafOfModules.LocalGeneratorsData.bind (fun _ : ULift.{u + 1} Unit => Z₀) hcov
        (fun _ => qZ)).generators i).I =
      (qZ.generators ((SheafOfModules.LocalGeneratorsData.bind_I
        (fun _ : ULift.{u + 1} Unit => Z₀) hcov (fun _ => qZ)).mp i).2).I := by
    rw [SheafOfModules.LocalGeneratorsData.bind_generators]
    have cast_I (U V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (h : U = V)
        (G' : (G.over U).GeneratingSections) :
        (cast (congrArg (fun X => (G.over X).GeneratingSections) h) G').I = G'.I := by
      cases h
      rfl
    exact (cast_I _ _ (congrFun (SheafOfModules.LocalGeneratorsData.bind_X
      (fun _ : ULift.{u + 1} Unit => Z₀) hcov (fun _ => qZ)) i).symm _).trans
      (SheafOfModules.GeneratingSections.ofIteratedSlice_I _)
  exact ⟨Equiv.cast hgenI |>.trans (hrankZ _).some⟩

end HodgeAtoms.Stack
