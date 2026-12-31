module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.transitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules.derived_pullback.api
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence

/-!
# The map of a chart to the conormal complex, represented on cochains
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

/-- The derived functor of an exact equivalence of abelian categories is faithful. -/
private theorem mapDerivedCategory_faithful {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] (F : A ⥤ B) [F.IsEquivalence] [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] : F.mapDerivedCategory.Faithful := by
  have hadd : F.asEquivalence.functor.Additive := ‹F.Additive›
  have h : F.asEquivalence.functor.mapDerivedCategory.IsEquivalence := by
    rw [← Equivalence.mapDerivedCategory_functor]
    infer_instance
  have h' : F.mapDerivedCategory.IsEquivalence := h
  infer_instance

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- On an embedding chart, a map representing in degree `-1` the pullback of a derived map `K ⟶ L`
followed by the conormal end of the chart is the degree `-1` component of a map of complexes on the
slice which represents the derived map followed by the conormal comparison of the chart. -/
theorem normalChartConormalComparison.exists_representative {X S : StackInGroupoids.{0}}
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
    let OU := ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)
    let EU := SheafOfModules.{1} OU
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    letI := derivedSheafLocallySmall OU
    letI locU : HasDerivedCategory.{1} EU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
    letI : res.Additive := ⟨by intros; rfl⟩
    let L := A.cotangentObject hX hS
    let model : E ⥤ EU := normalChartSliceModules hX Z
    let RU := structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor
    let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism chart.toSource hX hU
    let pull : SheafOfModules.{1} (ringCatSheaf R) ⥤ EU := Sheaf.modulePullback R RU η
    let D : DerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R)) ⥤ DerivedCategory.{1} EU :=
      dmStackDerivedPullback chart.toSource hX hU
    letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
    ∀ [HasDerivedCategory.{1} E] {M G : E} (d : M ⟶ G)
      (fixesConormal : (uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (model.obj M)) → Prop)
      (fixesSmooth : (uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj Ω).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (model.obj G)) → Prop)
      (conormalMap : (res.mapDerivedCategory (C₂ := E)).obj L ⟶
        DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))),
      normalChartConormalComparison hX hS A chart P U Ω omegaModel d fixesConormal fixesSmooth conormalMap →
      ∃ (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U (model.obj M))
        (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj (model.obj M))⟦(1 : ℤ)⟧)
        (ordinary : pull ≅ res ⋙ model),
        fixesConormal modelM ∧ isChartConormalEnd chart.i I (model.obj M) modelM closed ∧
        normalChartModulePullbackComparison hX Z ordinary ∧
        ∀ (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) (ψ : DerivedCategory.Q.obj K ⟶ L)
          {G' : E} (_ : IsZero G') (d' : M ⟶ G') (s : Arrow.mk d ⟶ Arrow.mk d') (_ : s.left = 𝟙 M)
          (γ : pull.obj (K.X (-1)) ⟶ model.obj M)
          (δ : D.obj L ⟶ I.cotangentObject hU hP.isAlgebraicStack)
          (_ : δ = (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
            chart.toSource chart.toTarget chart.overTarget.symm A I).val),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1) K (model.obj M)
              (D.map ψ ≫ δ ≫ conormalTruncationMap closed) γ →
          ∃ f : (res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
              (cochainDoubleFunctor E (-1)).obj (Arrow.mk d'),
            (res.mapDerivedCategoryFactors (C₂ := E)).hom.app K ≫ DerivedCategory.Q.map f =
              (res.mapDerivedCategory (C₂ := E)).map ψ ≫ conormalMap ≫
                DerivedCategory.Q.map ((cochainDoubleFunctor E (-1)).map s) ∧
            ordinary.hom.app (K.X (-1)) ≫ model.map (f.f (-1) ≫
              (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) = γ := by
  intro R Z E OU EU hU hP res L model RU η pull D locE M G d fixesConormal fixesSmooth conormalMap h
  obtain ⟨modelM, modelG, hM, hG, lim, colim, add, compare, hcompare, smooth, closed, hsmooth,
    hclosed, hcochain, htrans⟩ := h
  let _ := derivedSheafLocallySmall OU
  let locU : HasDerivedCategory.{1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  let locZ : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
    (ofAlgSpace Z.V).toSchPseudofunctor))) := locU
  let resLim : PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.1
  let resColim : PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z) :=
    (sliceModuleRestriction_exact (ringCatSheaf R) Z).1.2
  let resAdd : (SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z).Additive := ⟨by intros; rfl⟩
  let modLim : PreservesFiniteLimits (normalChartSliceModules hX Z) := lim
  let modColim : PreservesFiniteColimits (normalChartSliceModules hX Z) := colim
  let modAdd : (normalChartSliceModules hX Z).Additive := add
  obtain ⟨ordinary, hord, hcomp⟩ := (normalChartDerivedPullbackComparison_iff hX Z compare).1 hcompare
  refine ⟨modelM, _, closed, ordinary, hM, hclosed, hord, ?_⟩
  intro K ψ G' hG' d' s hs γ δ hδ hγ
  have pullAdd : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have hequiv : model.IsEquivalence := normalChartSliceModules_isEquivalence X hX Z
  have hfaith : model.mapDerivedCategory.Faithful := mapDerivedCategory_faithful model
  exact isConormalTransitivityComparison.exists_map_to_double (A := SheafOfModules.{1} (ringCatSheaf R)) (B := E)
    (C := EU) (F := res) (G := model) (H := pull) (LH := D)
    compare ordinary (hcomp K) hG' s hs conormalMap (normalChartEtaleCotangentIso hX hS chart hU A U) htrans δ
    ((normalChartEtaleCotangentIso_comp_immersion hX hS chart hU hP A U _).trans hδ.symm) ψ γ hγ

end HodgeAtoms.Stack
