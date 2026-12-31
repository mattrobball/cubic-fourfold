module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.model_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.sliceTransitivity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- On the common scheme, the normalized map on the slice becomes
the descent for the chart square followed by the conormal truncation. -/
theorem markedNormalizedProjection {X S : StackInGroupoids.{u}}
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
      let _conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))
      let ConormalModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj M)
      let SmoothModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj Ω).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj G)
      ∀ (fixesConormal : ConormalModel → Prop) (fixesSmooth : SmoothModel → Prop)
        (data : NormalChartTransitivityData d (resDerived.obj L)),
        normalChartConormalComparison hX hS A chart P U Ω omegaModel d fixesConormal fixesSmooth
          data.conormalMap →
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
        ∃ modelM : ConormalModel, fixesConormal modelM ∧
        ∃ (lim : PreservesFiniteLimits modelOnChart) (colim : PreservesFiniteColimits modelOnChart)
        (add : modelOnChart.Additive),
        letI := lim
        letI := colim
        letI := add
        let modelDerived := modelOnChart.mapDerivedCategory (C₁ := E) (C₂ := EU)
        ∃ compare : dmStackDerivedPullback chart.toSource hX hU ≅ resDerived ⋙ modelDerived,
          @normalChartDerivedPullbackComparison _ hX Z locX loc locU _ _ _ _ _ _ compare ∧
          ∃ (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
              (I.cotangentObject hU hP.isAlgebraicStack) ≅
            ((DerivedCategory.singleFunctor EU 0).obj (modelOnChart.obj M))⟦(1 : ℤ)⟧),
          @isChartConormalEnd _ _ chart.i locU I (modelOnChart.obj M) modelM closed ∧
          modelDerived.map (data.etaleIso.hom ≫ data.immersionMap ≫
            conormalTruncationMap data.conormalTruncIso) ≫
              (modelOnChart.mapDerivedCategorySingleFunctor (-1)).hom.app M =
          compare.inv.app L ≫
            (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
              chart.toSource chart.toTarget chart.overTarget.symm A I).val ≫
            conormalTruncationMap closed := by
  intro R Z E loc M G d res L model resDerived conormal ConormalModel SmoothModel
    fixesConormal fixesSmooth data h
  obtain ⟨m, _, hm, -, lim, colim, add, compare, hcomp, smooth, closed, -, hend, -, ht⟩ := h
  intro hU hP OU EU I modelOnChart
  have := derivedSheafLocallySmall OU
  let locU : HasDerivedCategory.{u + 1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  refine ⟨m, hm, lim, colim, add, compare, hcomp, closed, hend, ?_⟩
  let F : E ⥤ EU := model
  have : PreservesFiniteLimits F := lim
  have : PreservesFiniteColimits F := colim
  have : F.Additive := add
  have hv := markedModelProjection F d (etaleIso :=
    (compare.symm.app L ≪≫ normalChartEtaleCotangentIso hX hS chart hU A U))
    (ambientMap := normalChartAmbientCotangentMap hS chart hU hP P U)
    (immersionMap := normalChartImmersionCotangentMap hS chart hU hP U I)
    (smoothIso := smooth) (closed := closed) data.conormalMap data.transitivityComparison ht
  refine hv.trans ?_
  rw [← normalChartEtaleCotangentIso_comp_immersion hX hS chart hU hP A U I]
  simp only [Iso.trans_hom, Category.assoc]
  rfl

end HodgeAtoms.Stack
