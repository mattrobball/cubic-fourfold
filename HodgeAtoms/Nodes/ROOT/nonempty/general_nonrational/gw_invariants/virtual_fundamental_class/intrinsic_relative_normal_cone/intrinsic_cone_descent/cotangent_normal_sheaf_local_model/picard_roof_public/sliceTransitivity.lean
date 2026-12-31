module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.transitivityReflection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- The transitivity comparison on the chart gives transitivity data on the
étale slice with the specified comparison map. -/
theorem normalChartConormalComparison.exists_slice_data {X S : StackInGroupoids.{u}}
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
      ∀ (fixesConormal : ConormalModel → Prop) (fixesSmooth : SmoothModel → Prop)
        (μ : resDerived.obj L ⟶ conormal),
        normalChartConormalComparison hX hS A chart P U Ω omegaModel d fixesConormal fixesSmooth μ →
          ∃ data : NormalChartTransitivityData d (resDerived.obj L), data.conormalMap = μ := by
  intro R Z E loc M G d res L model resDerived conormal ConormalModel SmoothModel
    fixesConormal fixesSmooth μ h
  obtain ⟨_, _, -, -, lim, colim, add, compare, -, smooth, closed, -, -, -, ht⟩ := h
  let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
  let EU := SheafOfModules.{u + 1} OU
  have := derivedSheafLocallySmall OU
  let locU : HasDerivedCategory.{u + 1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  let F : E ⥤ EU := model
  have : PreservesFiniteLimits F := lim
  have : PreservesFiniteColimits F := colim
  have : F.Additive := add
  have : F.IsEquivalence := normalChartSliceModules_isEquivalence_general hX Z
  refine NormalChartTransitivityData.exists_of_equivalence F d μ
    ((cochainDoubleFunctor_mapComplex F (-1)).choose.app (Arrow.mk d)).symm
    ⟨_, _, _, _, _, _, smooth, closed, _, ht⟩ rfl

end HodgeAtoms.Stack
