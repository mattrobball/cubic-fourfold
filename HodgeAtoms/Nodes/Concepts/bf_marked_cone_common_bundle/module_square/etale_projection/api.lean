module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.normalized_projection
public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- Intrinsic chart normalization after forgetting the ambient smooth term. -/
def MarkedEtaleProjection {X S : StackInGroupoids.{u}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [locP : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject chart).object
    let E := SheafOfModules.{u + 1} (ringCatSheaf (R.over Z))
    ∀ [loc : HasDerivedCategory.{u + 1} E] (M : E),
      let res := SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) Z
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
      letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
      letI : res.Additive := ⟨by intros; rfl⟩
      let L := A.cotangentObject hX hS
      let model := normalChartSliceModules hX Z
      let resDerived := res.mapDerivedCategory (C₂ := E)
      let ConormalModel := uliftModulePresheaf.{u+1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U (model.obj M)
      (ConormalModel → Prop) →
      (resDerived.obj L ⟶ (DerivedCategory.singleFunctor E (-1)).obj M) → Prop := by
  intro R Z E loc M res L model resDerived ConormalModel fixesConormal x
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  letI : res.Additive := ⟨by intros; rfl⟩
  exact (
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
          modelDerived.map x ≫
              (modelOnChart.mapDerivedCategorySingleFunctor (-1)).hom.app M =
          compare.inv.app L ≫
            (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
              chart.toSource chart.toTarget chart.overTarget.symm A I).val ≫
            conormalTruncationMap closed)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- A matched conormal comparison induces the intrinsic normalization,
without any condition on the choice of smooth model. -/
theorem markedEtaleProjectionOfMatch {X S : StackInGroupoids.{u}}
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
        ∀ μ : resDerived.obj L ⟶ _conormal,
        normalChartConormalComparison hX hS A chart P U Ω omegaModel d fixesConormal fixesSmooth μ →
        HEq μ data.conormalMap →
        MarkedEtaleProjection hX hS A chart M fixesConormal
          (data.etaleIso.hom ≫ data.immersionMap ≫ conormalTruncationMap data.conormalTruncIso) := by
  intro R Z E loc M G d res L model resDerived conormal ConormalModel SmoothModel
    fixesConormal fixesSmooth data μ hm he
  have h : μ = data.conormalMap := eq_of_heq he
  subst μ
  unfold MarkedEtaleProjection
  exact markedNormalizedProjection hX hS A chart P U Ω omegaModel d fixesConormal fixesSmooth data hm

end HodgeAtoms.Stack
