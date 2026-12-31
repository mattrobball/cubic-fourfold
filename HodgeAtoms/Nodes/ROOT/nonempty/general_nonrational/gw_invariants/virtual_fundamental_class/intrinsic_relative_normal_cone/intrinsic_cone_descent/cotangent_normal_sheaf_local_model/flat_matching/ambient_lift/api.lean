module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.chosen_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ambient_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
public section
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
attribute [local instance] _root_.Child1 cechSiteHasDerivedCategory

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
theorem chartAmbient_lift {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (locQ : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor))))
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))]
    (hU : IsDeligneMumford (schemeStack chart.U))
    (hP : IsDeligneMumford (schemeStack chart.P))
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (q : RelativeDmCotangentPresentationMap P U (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) (chart.overTarget ≪≫
        (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
          (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)).symm)) :
    let f := @normalChartAmbientCotangentMap X S p hS chart hU hP locP locU P U
    let g := @normalChartAmbientCotangentMap X S p hS chart hU hP locQ locU P U
    ∃ i : ((@dmStackDerivedPullback _ _ (schemeStackMap chart.i) hP hU locP locU).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP)) ≅
      ((@dmStackDerivedPullback _ _ (schemeStackMap chart.i) hP hU locQ locU).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locQ)),
      i.hom ≫ g = f := by
  intro f g
  let v := chart.toSource.vcomp p
  let a := chart.overTarget ≪≫
    (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) v).symm
  have hq (lc : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))) :
      letI := lc
      normalChartAmbientCotangentMap hS chart hU hP P U = q.cotangentMap hP hU hS hS := by
    let := lc
    exact (relativeDmCotangent_pasting hP hU hU hS hS hS (schemeStackMap chart.i) (𝟙 _) (𝟙 _) (𝟙 _)
      a ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v).trans
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v).symm) P U U).2.2 q
  dsimp only [f, g]
  rw [hq locP, hq locQ, RelativeDmCotangentPresentationMap.cotangentMap_def,
    RelativeDmCotangentPresentationMap.cotangentMap_def]
  let idX : (schemeStack chart.P).toSchPseudofunctor ⟶ (schemeStack chart.P).toSchPseudofunctor := 𝟙 _
  let idX' : (schemeStack chart.U).toSchPseudofunctor ⟶ (schemeStack chart.U).toSchPseudofunctor := 𝟙 _
  let idS : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let idS' : S.toSchPseudofunctor ⟶ S.toSchPseudofunctor := 𝟙 _
  let hIdX := stackIdentity_isRepresentable (schemeStack chart.P)
  let hIdX' := stackIdentity_isRepresentable (schemeStack chart.U)
  let hIdS := stackIdentity_isRepresentable S
  let hIdS' := stackIdentity_isRepresentable S
  let cellX := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (schemeStackMap chart.i)).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (schemeStackMap chart.i)).symm
  let cellS := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (𝟙 S.toSchPseudofunctor)).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (𝟙 S.toSchPseudofunctor)).symm
  let pc := relativeCechSquareSourceMap hP.isAlgebraicStack hU.isAlgebraicStack
    idX idX' hIdX hIdX' (schemeStackMap chart.i) (schemeStackMap chart.i) cellX P.source U.source q.sourceMap q.sourceComm
  let qc := relativeCechSquareSourceMap hS hS idS idS' hIdS hIdS' (𝟙 S.toSchPseudofunctor) (𝟙 S.toSchPseudofunctor) cellS
    P.base U.base q.baseMap q.baseComm
  let H := q.totalSquares hP hU hS hS
  let cellF := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) chart.toTarget).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) chart.toTarget).symm
  let cellF' := (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v).trans
    (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) v).symm
  let d := relativeCechSquareSourceMap hS hP.isAlgebraicStack idS idX
    hIdS hIdX chart.toTarget chart.toTarget cellF P.base P.source P.chartMap P.chartComm
  let d' := relativeCechSquareSourceMap hS hU.isAlgebraicStack idS' idX'
    hIdS' hIdX' v v cellF' U.base U.source U.chartMap U.chartComm
  let ε := relativeCotangentAugmentation hP.isAlgebraicStack idX hIdX P.source hP
  let ε' := relativeCotangentAugmentation hU.isAlgebraicStack idX' hIdX' U.source hU
  have hcng := ringedToposCotangentDescendedMap_changeLocalization
    ε ε' (inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU)
    (SimplicialSpaceEtaleSite.ringedToposMorphism pc
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pc))
    (SimplicialSpaceEtaleSite.ringedToposMorphism qc
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qc))
    (SimplicialSpaceEtaleSite.ringedToposMorphism d
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d))
    (SimplicialSpaceEtaleSite.ringedToposMorphism d'
      (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d'))
    H.2.choose_spec.choose_spec.choose H.1.choose_spec.choose locP locQ
  dsimp only [RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, CategoryTheory.Functor.id_obj]
  with_reducible_and_instances refine hcng ?_
  intro lc
  let := lc
  let L := P.cotangentObject hP hS
  let M := (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj L
  let adj := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  have hle : M.IsLE 0 :=
    (ringedToposTotalLeftPullback_structures _ _
      (inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU)).2.1 0 L
        (relativeDmCotangent_isLE P hP hS)
  have hu := relativeDmCotangentUnitIso U hU hS M 0 hle
    (stacksTag08F4DerivedPullbackQcoh (schemeStackMap chart.i) hP hU L
      (relativeDmCotangent_cohomology_isQuasicoherent P hP hS)) adj
  have hc := relativeDmCotangentDescent_counit_isIso P hP hS
  dsimp only [M, L, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, dmStackDerivedPullback, CategoryTheory.Functor.id_obj] at hu
  with_reducible_and_instances exact ⟨hu,hc⟩

end HodgeAtoms.Stack
