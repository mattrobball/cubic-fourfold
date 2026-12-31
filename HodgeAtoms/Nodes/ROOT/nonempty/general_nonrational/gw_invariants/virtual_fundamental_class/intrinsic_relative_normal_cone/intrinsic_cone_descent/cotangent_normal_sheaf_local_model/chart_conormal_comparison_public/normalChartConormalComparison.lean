module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_cochain_comparison_public.isChartConormalCochainModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartSmoothEnd
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartEtaleCotangentIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartImmersionCotangentMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- The map from the restricted cotangent complex to the conormal complex fits
the comparison of transitivity triangles for the chosen embedding. -/
def normalChartConormalComparison {X S : StackInGroupoids.{u}}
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
    ∀ [HasDerivedCategory.{u + 1} E] {M G : E} (d : M ⟶ G),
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
      (ConormalModel → Prop) → (SmoothModel → Prop) → (resDerived.obj L ⟶ conormal) → Prop := by
  intro R Z E loc M G d res L model resDerived conormal ConormalModel SmoothModel
    fixesConormal fixesSmooth conormalMap
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  letI : res.Additive := ⟨by intros; rfl⟩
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
  exact ∃ (modelM : ConormalModel) (modelG : SmoothModel),
    fixesConormal modelM ∧ fixesSmooth modelG ∧
    ∃ (lim : PreservesFiniteLimits modelOnChart) (colim : PreservesFiniteColimits modelOnChart)
    (add : modelOnChart.Additive),
    letI := lim
    letI := colim
    letI := add
    let modelDerived := modelOnChart.mapDerivedCategory (C₁ := E) (C₂ := EU)
    ∃ compare : dmStackDerivedPullback chart.toSource hX hU ≅ resDerived ⋙ modelDerived,
      @normalChartDerivedPullbackComparison _ hX Z locX loc locU _ _ _ _ _ _ compare ∧
      let etale := compare.symm.app L ≪≫ normalChartEtaleCotangentIso hX hS chart hU A U
      let toChart := modelOnChart.mapDerivedCategoryFactors.app
        ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) ≪≫
        (@DerivedCategory.Q EU _ _ locU).mapIso
          ((cochainDoubleFunctor_mapComplex modelOnChart (-1)).choose.app (Arrow.mk d)).symm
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
      ∃ (smooth : D.obj LP ≅ single.obj (modelOnChart.obj G))
        (closed : (τ.truncGE (-1)).obj LI ≅ (single.obj (modelOnChart.obj M))⟦(1 : ℤ)⟧),
        (∃ μ : (Sheaf.modulePullback.{u+1} _ _ η).obj (H.obj LP) ⟶ model.obj G,
          isChartModulePullbackMap chart.i Ω (H.obj LP) (modelOnChart.obj G) omegaModel modelG μ ∧
          isChartSmoothEnd η LP (modelOnChart.obj G) μ smooth) ∧
        @isChartConormalEnd _ _ chart.i locU I (modelOnChart.obj M) modelM closed ∧
        isChartConormalCochainModel hS chart hU hP P U I (modelOnChart.map d) smooth closed
          (etale.inv ≫ modelDerived.map conormalMap ≫ toChart.hom) ∧
        isConormalTransitivityComparison (modelOnChart.map d) etale ambient immersion smooth closed
          (modelDerived.map conormalMap ≫ toChart.hom)

end HodgeAtoms.Stack
