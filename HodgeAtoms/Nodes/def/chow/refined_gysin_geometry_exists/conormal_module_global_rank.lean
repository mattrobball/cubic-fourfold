module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_chart_rank
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.conormal_module_realization_rank
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.smoothEtaleCotangentComparisonEtaleRealizationLocallyFree
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.etale_module_realization_finite_type
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.regular_immersion_conormal_locally_free
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart_site_point_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteTypeLocality
import StacksFrontier.CategoryTheory.Sites.SliceTopos.IteratedSliceSheafification
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleZariskiChartDescentLocallyFreeChartComparison
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic

/-!
# Rank-`d` local frames for the conormal module on the small étale site

Step 3 of the `refined_gysin_conormal_module` proof (board #105574). The regular chart of
Step 1 carries a regular immersion whose conormal sheaf realizes the restriction of the conormal
module, and Step 2 supplies rank-`d` local generators for its étale realization. Transporting along
the chart comparison and descending the generators along the covering sieve gives rank-`d` local
frames for the conormal module on `Y'_et`.
-/

public noncomputable section

attribute [local instance] CategoryTheory.uliftCategory

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The conormal module of a representable regular closed immersion of constant codimension `d`
admits locally free local generators data on the small étale site of `Y'` whose local index
types are all equivalent to `Fin d`. -/
theorem dmConormalModule_localGeneratorsData_rank
    {K : Type u} [Field K] {Y' Y : StackOver (Spec (CommRingCat.of K))}
    (hY' : IsSeparatedDMFiniteType Y') (hY : IsSeparatedDMFiniteType Y)
    (i : StackOver.Hom Y' Y) (d : ℕ)
    (hi : IsStackRegularClosedImmersionOfCodimension d i.left) :
    ∃ q : (dmConormalModule i.left hY.1 hY'.1).LocalGeneratorsData.{u + 1},
      q.IsLocallyFreeData ∧ ∀ k : q.I, Nonempty ((q.generators k).I ≃ Fin d) := by
  classical
  let M := dmConormalModule i.left hY.1 hY'.1
  obtain ⟨c, hci, hsj, hreg, ⟨e⟩⟩ :=
    dmConormalModule_regularChart_exists hY' hY i d hi
  let M₀ := (relativeChartRestriction c.source.object).obj M
  let E := etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
    c.schemeMap.conormal.obj (HodgeAtoms.conormalSheaf_isQuasicoherent c.schemeMap)
  haveI : AlgebraicGeometry.IsClosedImmersion c.schemeMap := hci
  obtain ⟨qE, hqE_LF, hrankE⟩ :=
    etaleModuleRealization_conormal_localGeneratorsData_rank
      (X := c.source.object.V) (Z := c.source.U) (P := c.target.U)
      (g := c.source.chart.hom) (j := c.schemeMap) (d := d) hreg
  let q : M₀.LocalGeneratorsData.{u + 1} := qE.ofIso e.symm
  have hqLF : q.IsLocallyFreeData := by
    refine ⟨fun k => ?_⟩
    change IsIso ((qE.generators k).ofEpi
      ((SheafOfModules.overFunctor _ (qE.X k)).mapIso e.symm).hom).π
    rw [SheafOfModules.GeneratingSections.ofEpi_π]
    exact IsIso.comp_isIso' (hqE_LF.isIso k) inferInstance
  have hrankQ : ∀ k : q.I, Nonempty ((q.generators k).I ≃ Fin d) := by
    intro k
    have hI : (q.generators k).I = (qE.generators k).I := by
      change ((qE.generators k).ofEpi
        ((SheafOfModules.overFunctor _ (qE.X k)).mapIso e.symm).hom).I = _
      rw [SheafOfModules.GeneratingSections.ofEpi_I]
    rw [hI]
    exact hrankE k
  let J := etaleTopology Y'.X.toSchPseudofunctor
  have hcov₀ : ∀ W' : AlgebraicSpaceEtaleObject Y'.X.toSchPseudofunctor,
      Sieve.ofObjects (fun _ : ULift.{u + 1} Unit => c.source.object) W' ∈ J W' := by
    intro W'
    exact etaleTopology_sieve_mem_of_pointSurj
      (fun {W} g _ => etaleSiteHom_isEtale Y'.X hY'.1 g)
      (fun x => by
        obtain ⟨Z', f, g, z', hz⟩ :=
          atlasOpenChart_site_point_lift c.source.object hsj W' x
        exact ⟨Z', f, (Sieve.mem_ofObjects_iff _ f).mpr ⟨ULift.up (), ⟨g⟩⟩, z', hz⟩)
  let Wfam : q.I → AlgebraicSpaceEtaleObject Y'.X.toSchPseudofunctor := fun i =>
    (relativeChartSiteFunctor c.source.object).obj (q.X i)
  have hchart₀ : Sieve.ofObjects Wfam c.source.object ∈ J c.source.object := by
    obtain ⟨U, aa, haa⟩ := c.source.object.V.property.exists_etaleAtlas
    let s0 : AlgSpace.ofScheme.obj U ⟶ c.source.object.V := ObjectProperty.homMk aa
    let B0obj : AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
      { V := AlgSpace.ofScheme.obj U
        v := HodgeAtoms.Stack.ofPresheafHom s0.hom
        isEtale := (isEtaleSpaceHom_iff s0).1 (isEtaleSpaceHom_of_etaleAtlas s0 haa) }
    let B0 : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor =>
          A.object) :=
      (⟨B0obj, U, Iso.refl _⟩ :
        SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor)
    let Fc := relativeChartSiteFunctor c.source.object
    let e' : Fc.obj B0 ⟶ c.source.object := ⟨s0, Iso.refl _⟩
    have hecover : Sieve.ofArrows (fun _ : PUnit.{u + 1} => Fc.obj B0) (fun _ => e') ∈
        J c.source.object := by
      apply Precoverage.generate_mem_toGrothendieck
      rw [etalePrecoverage_mem_iff]
      refine ⟨?_, ?_⟩
      · intro T' f hf
        obtain ⟨_⟩ := hf
        exact isEtaleSpaceHom_of_etaleAtlas s0 haa
      · intro x
        obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj U)) (by
          refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
          simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 U))) aa haa x
        exact ⟨Fc.obj B0, e', Presieve.ofArrows.mk PUnit.unit, y, hy⟩
    have hFB0 : Sieve.ofObjects Wfam (Fc.obj B0) ∈ J (Fc.obj B0) := by
      haveI : Fc.IsContinuous
          (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
          J := relativeChartSiteFunctor_continuous c.source.object
      have hpush := (CoverPreserving.of_isContinuous Fc
        (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) J).cover_preserve
          (q.coversTop B0)
      refine J.superset_covering ?_ hpush
      intro Z' g hg
      obtain ⟨Zc, β, α, hβ, rfl⟩ := hg
      obtain ⟨i', ⟨m⟩⟩ := (Sieve.mem_ofObjects_iff _ β).mp hβ
      exact ⟨i', ⟨α ≫ Fc.map m⟩⟩
    refine J.transitive hecover _ ?_
    intro Z' g hg
    obtain ⟨⟨⟩, a', rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
    rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
    exact J.pullback_stable a' hFB0
  have hcover : J.CoversTop Wfam := by
    intro W'
    refine J.transitive (hcov₀ W') _ ?_
    intro Z' g hg
    obtain ⟨x, ⟨lift⟩⟩ := (Sieve.mem_ofObjects_iff _ g).mp hg
    rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
    exact J.pullback_stable lift hchart₀
  let σ := fun (k : q.I) j => Stacks.SheafOfModules.mkOver (M := M) (V := Wfam k)
    (show M.val.presheaf.obj (op (Wfam k)) from
      Stacks.SheafOfModules.evalOver (M := M₀) (V := q.X k) ((q.generators k).s j))
  have hpi : ∀ k, IsIso ((M.over (Wfam k)).freeHomEquiv.symm (σ k)) := by
    intro k
    exact relativeChartGeneratorComparisonIsIso hY'.1 c.source.object M (q.X k)
      ((q.generators k).s) (hqLF.isIso k)
  let globalData : M.LocalGeneratorsData.{u + 1} :=
    { I := q.I
      X := Wfam
      coversTop := hcover
      generators := fun k =>
        { I := (q.generators k).I
          s := σ k
          epi := ⟨fun {Z g h H} => by
            letI := hpi k
            have h1 := congrArg
              (inv ((M.over (Wfam k)).freeHomEquiv.symm (σ k)) ≫ ·) H
            simpa using h1⟩ } }
  have hglobalLF : globalData.IsLocallyFreeData := ⟨fun k => hpi k⟩
  have hrankGlobal : ∀ k : globalData.I, Nonempty ((globalData.generators k).I ≃ Fin d) := by
    intro k
    exact hrankQ k
  exact ⟨globalData, hglobalLF, hrankGlobal⟩

end HodgeAtoms.Stack
