module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.slice_representative.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- A representative computed with a different conormal end gives a cochain
map in the prescribed chart comparison. The isomorphism relating its negative
component to the original representative preserves the marked sections. -/
theorem normalChartConormalComparison.exists_frame_representative {X S : StackInGroupoids.{0}}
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
      ∀ (N : EU) (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
            schemeEtaleZariskiModulePresheaf chart.U N)
        (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
        (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
          ((DerivedCategory.singleFunctor EU 0).obj N)⟦(1 : ℤ)⟧),
        isChartConormalEnd chart.i I N r closed →
        ∀ (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf R)) ℤ) (ψ : DerivedCategory.Q.obj K ⟶ L)
          {G' : E} (_ : IsZero G') (d' : M ⟶ G') (s : Arrow.mk d ⟶ Arrow.mk d') (_ : s.left = 𝟙 M)
          (γ : pull.obj (K.X (-1)) ⟶ N)
          (δ : D.obj L ⟶ I.cotangentObject hU hP.isAlgebraicStack)
          (_ : δ = (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap chart.i)
            chart.toSource chart.toTarget chart.overTarget.symm A I).val),
          RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1) K (N)
              (D.map ψ ≫ δ ≫ conormalTruncationMap closed) γ →
          ∃ (modelM : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
              ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
                schemeEtaleZariskiModulePresheaf chart.U (model.obj M))
            (ordinary : pull ≅ res ⋙ model) (b : N ≅ model.obj M)
            (f : (res.mapHomologicalComplex (ComplexShape.up ℤ)).obj K ⟶
              (cochainDoubleFunctor E (-1)).obj (Arrow.mk d')),
            fixesConormal modelM ∧ normalChartModulePullbackComparison hX Z ordinary ∧
            (∀ (W : chart.U.Opens) (s : ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val.obj (op W)),
              ((Sheaf.moduleDirectImage (HodgeAtoms.SchemeEtaleZariski.etaleZariskiRingedToposMorphism chart.U)).map
                b.hom).val.app (op (AsSmall.equiv.functor.obj W))
                  (r.hom.app (op W) (ULift.up s)) = modelM.hom.app (op W) (ULift.up s)) ∧
            (res.mapDerivedCategoryFactors (C₂ := E)).hom.app K ≫ DerivedCategory.Q.map f =
              (res.mapDerivedCategory (C₂ := E)).map ψ ≫ conormalMap ≫
                DerivedCategory.Q.map ((cochainDoubleFunctor E (-1)).map s) ∧
            ordinary.hom.app (K.X (-1)) ≫ model.map (f.f (-1) ≫
              (doubleXIso₀ d' (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl)).hom) = γ ≫ b.hom := by
  intro R Z E OU EU hU hP res L model RU η pull D locE M G d fixesConormal fixesSmooth conormalMap h
  intro N r I closed hI K ψ G' hG d' s hs γ δ hδ hγ
  let _ := derivedSheafLocallySmall OU
  let locU : HasDerivedCategory.{1} EU :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso EU (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EU))
  obtain ⟨modelM, I', closed', ordinary, hm, hI', ho, hr⟩ :=
    normalChartConormalComparison.exists_representative hX hS A chart P U Ω omegaModel
      d fixesConormal fixesSmooth conormalMap h
  obtain ⟨b, hb, hv⟩ := isChartConormalEnd.compare chart.i I I' N (model.obj M) r modelM closed closed' hI hI'
  have hc := dmCotangentComparisonChangeTarget (f' := schemeStackMap chart.i) hX hU hS hP.isAlgebraicStack
    chart.toSource chart.toTarget chart.overTarget.symm A I I'
  let _ : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  have hg := hγ.comp_map b.hom
  rw [hδ, Category.assoc, Category.assoc, ← hb, ← Category.assoc _ _ (conormalTruncationMap closed'), hc] at hg
  obtain ⟨f, hf, hf'⟩ := hr K ψ hG d' s hs (γ ≫ b.hom) _ rfl hg
  exact ⟨modelM, ordinary, b, f, hm, ho, hv, hf, hf'⟩

end HodgeAtoms.Stack
