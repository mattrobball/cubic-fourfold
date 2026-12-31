module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverSchemeCoefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack




attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
-- Identify the represented scheme with the algebraic space of the chart object.
set_option backward.isDefEq.respectTransparency false in
/-- A normalized slice comparison determines coefficient identifications and
an intrinsic cochain model for the transported scheme conormal map. -/
theorem normalChartConormalComparison.chosenModel {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    (P : RelativeDmCotangentPresentation chart.toTarget)
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    (Ω : chart.P.Modules)
    (omegaModel : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
      schemeEtaleZariskiModulePresheaf chart.P
        ((DerivedCategory.homologyFunctor
          (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
            (schemeStack chart.P).toSchPseudofunctor))) 0).obj
          (@RelativeDmCotangentPresentation.cotangentObject _ _ _
            (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)) hS P locP))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z))
    ∀ [loc : HasDerivedCategory.{1} E] {M G : E} (d : M ⟶ G),
      let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
      letI : res.Additive := ⟨by intros; rfl⟩
      let L := A.cotangentObject hX hS
      let model := normalChartSliceModules hX Z
      let resDerived := res.mapDerivedCategory (C₂ := E)
      let conormal := DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))
      let ConormalModel := uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj M)
      let SmoothModel := uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj Ω).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj G)
      ∀ (fixesConormal : ConormalModel → Prop) (fixesSmooth : SmoothModel → Prop)
        (conormalMap : resDerived.obj L ⟶ conormal),
      @normalChartConormalComparison X S p hX hS A chart P U locX locP Ω omegaModel
        loc M G d fixesConormal fixesSmooth conormalMap →
  let hU := algebraicSpace_isDeligneMumford Z.V
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
  let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
  let EU := SheafOfModules.{1} OU
  letI := derivedSheafLocallySmall OU
  letI locU : HasDerivedCategory.{1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.V).toSchPseudofunctor))) := locU
  letI : HasDerivedCategory.{1}
      (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
        (ofAlgSpace (AlgSpace.ofScheme.obj chart.P)).toSchPseudofunctor))) := locP
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
    hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
  let modelOnChart : E ⥤ EU := model
  ∃ (modelM : ConormalModel) (modelG : SmoothModel),
    fixesConormal modelM ∧ fixesSmooth modelG ∧
    ∃ (lim : PreservesFiniteLimits modelOnChart) (colim : PreservesFiniteColimits modelOnChart)
      (add : modelOnChart.Additive),
    letI := lim
    letI := colim
    letI := add
    let modelDerived := modelOnChart.mapDerivedCategory (C₁ := E) (C₂ := EU)
    ∃ compare : dmStackDerivedPullback chart.toSource hX hU ≅ resDerived ⋙ modelDerived,
      @normalChartDerivedPullbackComparison _ hX Z locX loc locU _ _ _ _ _ _ compare ∧
      let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
      let τ := DerivedCategory.TStructure.t (C := EU)
      let single := DerivedCategory.singleFunctor EU 0
      let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
      let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
      let η := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
      let H := DerivedCategory.homologyFunctor
        (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
          (schemeStack chart.P).toSchPseudofunctor))) 0
      ∃ (smooth : D.obj LP ≅ single.obj (modelOnChart.obj G))
        (closed : (τ.truncGE (-1)).obj LI ≅ (single.obj (modelOnChart.obj M))⟦(1 : ℤ)⟧),
        (∃ μ : (Sheaf.modulePullback.{1} _ _ η).obj (H.obj LP) ⟶ model.obj G,
          isChartModulePullbackMap chart.i Ω (H.obj LP) (modelOnChart.obj G) omegaModel modelG μ ∧
          isChartSmoothEnd η LP (modelOnChart.obj G) μ smooth) ∧
        @isChartConormalEnd _ _ chart.i locU I (modelOnChart.obj M) modelM closed ∧
        isChartConormalCochainModel hS chart hU hP P U I (modelOnChart.map d) smooth closed
          (@CotangentLocal.chartSchemeConormalMap _ _ _ hX hS A chart U locX locU loc
            _ _ _ lim colim add compare (Arrow.mk d) conormalMap) := by
  refine fun {loc} {M G} d fixesConormal fixesSmooth conormalMap hc => ?_
  unfold normalChartConormalComparison at hc
  refine hc.elim fun m h => h.elim fun g h => ?_
  refine h.2.2.elim fun lim hl => hl.elim fun colim hh => hh.elim fun add ha => ?_
  refine ha.elim fun e he => he.2.elim fun smooth hs => hs.elim fun closed ht => ?_
  refine ⟨m, g, h.1, h.2.1, lim, colim, add, e, he.1, smooth, closed, ht.1, ht.2.1, ?_⟩
  unfold CotangentLocal.chartSchemeConormalMap
  exact ht.2.2.1

end HodgeAtoms.Stack
