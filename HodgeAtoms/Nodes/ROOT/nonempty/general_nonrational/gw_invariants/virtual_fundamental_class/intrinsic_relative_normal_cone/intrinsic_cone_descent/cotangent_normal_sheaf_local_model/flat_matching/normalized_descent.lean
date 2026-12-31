module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.transitivityReflection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.derived
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsAlongIsomorphism

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
public section

open CategoryTheory.Pretriangulated
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
theorem normalChartConormalComparison_of_chart {X S : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{u+1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    ∀ [loc : HasDerivedCategory.{u + 1} E] {M G : E} (d : M ⟶ G),
      let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
      letI : res.Additive := ⟨by intros; rfl⟩
      let L := A.cotangentObject hX hS
      let model := normalChartSliceModules hX Z
      let resDerived := res.mapDerivedCategory (C₂ := E)
      let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))
      let ConormalModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj M)
      let SmoothModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj Ω).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj G)
      ∀ (fixesConormal : ConormalModel → Prop) (fixesSmooth : SmoothModel → Prop)
        (modelM : ConormalModel) (modelG : SmoothModel),
      fixesConormal modelM → fixesSmooth modelG →
      let hU := algebraicSpace_isDeligneMumford Z.V
      let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
      let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
      let EU := SheafOfModules.{u + 1} OU
      letI := derivedSheafLocallySmall OU
      letI locU : HasDerivedCategory.{u + 1} EU :=
        MorphismProperty.hasLocalizationOfLocallySmall
          (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
          (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
      letI : HasDerivedCategory.{u+1}
          (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor))) := locU
      letI : HasDerivedCategory.{u+1}
          (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
            (ofAlgSpace (AlgSpace.ofScheme.obj chart.P)).toSchPseudofunctor))) := locP
      let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
        hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
      let modelOnChart : E ⥤ EU := model
      let ambient := normalChartAmbientCotangentMap hS chart hU hP P U
      let immersion := normalChartImmersionCotangentMap hS chart hU hP U I
      let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
      let τ := DerivedCategory.TStructure.t (C := EU)
      let single := DerivedCategory.singleFunctor EU 0
      let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
      let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
      let η := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
      let H := DerivedCategory.homologyFunctor
        (SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing
          (schemeStack chart.P).toSchPseudofunctor))) 0
      ∀ (smooth : D.obj LP ≅ single.obj (modelOnChart.obj G))
        (closed : (τ.truncGE (-1)).obj LI ≅ (single.obj (modelOnChart.obj M))⟦(1 : ℤ)⟧)
        (c : U.cotangentObject hU hS ⟶ DerivedCategory.Q.obj
          ((cochainDoubleFunctor EU (-1)).obj (Arrow.mk (modelOnChart.map d)))),
        (∃ μ : (Sheaf.modulePullback.{u+1} _ _ η).obj (H.obj LP) ⟶ model.obj G,
          isChartModulePullbackMap chart.i Ω (H.obj LP) (modelOnChart.obj G) omegaModel modelG μ ∧
          isChartSmoothEnd η LP (modelOnChart.obj G) μ smooth) →
        @isChartConormalEnd _ _ chart.i locU I (modelOnChart.obj M) modelM closed →
        isChartConormalCochainModel hS chart hU hP P U I (modelOnChart.map d) smooth closed c →
        isConormalTransitivityComparison (modelOnChart.map d) (Iso.refl _) ambient immersion
          smooth closed c →
        ∃ μ : resDerived.obj L ⟶ conormal,
          @normalChartConormalComparison X S p hX hS A chart P U locX locP Ω omegaModel loc
            M G d fixesConormal fixesSmooth μ := by
  intro R Z E loc M G d res L model resDerived conormal ConormalModel SmoothModel
    fixesConormal fixesSmooth modelM modelG hm hg hU hP OU EU I F ambient immersion D τ
    single LP LI η H smooth closed c hs hc hco ht
  letI := derivedSheafLocallySmall OU
  letI locU : HasDerivedCategory.{u + 1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX Z
  have : F.Additive := F.additive_of_preserves_binary_products
  have : PreservesFiniteLimits F := inferInstance
  have : PreservesFiniteColimits F := inferInstance
  have : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  have : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  have : res.Additive := ⟨by intros; rfl⟩
  letI : HasDerivedCategory.{u+1} EU := locU
  obtain ⟨compare, hcompare⟩ := @exists_normalChartDerivedPullbackComparison X hX chart.U
    chart.toSource chart.etale locX loc locU
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
    (inferInstanceAs res.Additive) (inferInstanceAs (PreservesFiniteLimits F))
    (inferInstanceAs (PreservesFiniteColimits F)) (inferInstanceAs F.Additive)
  let cmp : dmStackDerivedPullback chart.toSource hX hU ≅ resDerived ⋙ F.mapDerivedCategory := compare
  let e := cmp.symm.app L ≪≫ normalChartEtaleCotangentIso hX hS chart hU A U
  let ν := e.hom ≫ c
  have : F.mapDerivedCategory.IsEquivalence :=
    Stacks.DerivedFunctor.isEquivalence_mapDerivedCategory F
  let k := ((cochainDoubleFunctor_mapComplex F (-1)).choose.app (Arrow.mk d)).symm
  let b := F.mapDerivedCategoryFactors.app ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) ≪≫
    (@DerivedCategory.Q EU _ _ locU).mapIso k
  let μ := F.mapDerivedCategory.preimage (ν ≫ b.inv)
  have he : ν = F.mapDerivedCategory.map μ ≫ b.hom := by
    rw [show F.mapDerivedCategory.map μ = ν ≫ b.inv from F.mapDerivedCategory.map_preimage _,
      Category.assoc, b.inv_hom_id]
    erw [Category.comp_id]
  refine ⟨μ, modelM, modelG, hm, hg, inferInstanceAs (PreservesFiniteLimits F),
    inferInstanceAs (PreservesFiniteColimits F), inferInstanceAs F.Additive,
    compare, hcompare, smooth, closed, hs, hc, ?_, ?_⟩
  · have h : e.inv ≫ F.mapDerivedCategory.map μ ≫ b.hom = c := by
      rw [← he]
      exact e.inv_hom_id_assoc c
    rw [h]
    exact hco
  · have hh := isConormalTransitivityComparison_of_iso (F.map d) e (Iso.refl _)
      ambient immersion smooth closed c ht
    rw [Iso.trans_refl] at hh
    rw [← he]
    exact hh

end HodgeAtoms.Stack
