module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainModelRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatConormalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialCanonical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_qc
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.CotangentLocal


open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
open HodgeAtoms.SchemeEtaleZariski
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

variable {Base : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
  (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
  (hStk : F.IsStack (Scheme.fppfTopology.over Base))
  (site : @StackBigFlatSite Base F (fun T => hF (op T)))
  (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
  {S : StackInGroupoids.{0}}
  {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  (chart : RelativeConeEmbeddingChart p)

attribute [local irreducible] normalChartSliceModules in
set_option cleanup.letToHave false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option backward.isDefEq.respectTransparency false in
/-- On one chart the two flat normalizations and the fixed differential
supply the Cartesian and ambient refinement comparisons for its intrinsic map. -/
theorem chartFlatCochain_refine (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (hU : IsDeligneMumford (schemeStack chart.U))
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (I : RelativeDmCotangentPresentation (schemeStackMap chart.i))
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)))]
    {A : QuasicoherentSheaf chart.U}
    (δ : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ A)
    (hδ : IsChartCotangentDifferential hS a chart A.obj δ.hom)
    (dat : ChartSliceData (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      site.structureSheafAsSmall.{0,1,1} (bigFlatToSmallEtaleRingedTopos F hF hStk site hX)
      (normalSheafChartEtaleObject chart).object ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))
      (geometricChartComparison
        (inducedFunctor (fun a : SchemeChartEtaleObjectData
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => a.object))
        (schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck))
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hX).geometric
        (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
        (normalSheafChartEtaleObject chart)))
    (sameScheme : (AsSmall.down.obj ((schemeChartToBigFlat F ⋙
          (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
            (normalSheafChartEtaleObject chart))).base.left = chart.U) :
  let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
  let RP := ringCatSheaf (EtaleRing chart.P)
  letI := derivedSheafLocallySmall RP
  letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} RP) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
  let ω := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
    (hS.diagonal chart.P chart.toTarget) a locP
  let Ω := ω.choose
  ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent),
  letI := chart.isClosedImmersion
  let M := chart.i.conormal
  let G : QuasicoherentSheaf chart.U := ⟨_, hG⟩
  ∀ (dQC : M ⟶ G), A = G → HEq dQC δ →
  let Z := normalSheafChartEtaleObject chart
  let q := (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj Z
  let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1}
      (ringCatSheaf (site.structureSheafAsSmall.{0,1,1}.over q)) :=
    sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
  let direct := Sheaf.moduleDirectImage.{1} dat.vA
  let model := normalChartSliceModules hX Z.object
  let E : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj (direct.obj (toFlat.obj M))
  let V : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj (direct.obj (toFlat.obj G))
  let d : E ⟶ V := model.map (direct.map (toFlat.map dQC))
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let cmp := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  let fixes (N : QuasicoherentSheaf chart.U) := isChartFlatModuleModel F hF hStk site hX chart N
    v cmp dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme (toFlat.obj N) rfl
  let conormalIso : (Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf ≅ (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj :=
    letI := chart.isClosedImmersion
    chart.i.conormalObjIsoPullbackKer.symm
  let conormalLift : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ⟶
      uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj M.obj.val :=
    PresheafOfModules.homMk
      (Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map conormalIso.hom.val)
        AddCommGrpCat.uliftFunctor.{1, 0})
      (fun A r m => congrArg ULift.up ((conormalIso.hom.val.app A).hom.map_smul r m.down))
  ∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U E)
    (rG : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj Ω).val ≅ schemeEtaleZariskiModulePresheaf chart.U V),
    (∃ r, fixes M r ∧ HEq rU.hom (conormalLift ≫ r.hom)) →
    (∃ r, fixes G r ∧ HEq rG r) →
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
  let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
  let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.P))) 0
  ∀ (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj LP ≅
      (DerivedCategory.singleFunctor _ 0).obj V)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj E)⟦(1 : ℤ)⟧)
    (_hc : isChartConormalEnd chart.i I E rU closed),
  ∀ (μ : (modulePullback _ _ ηi).obj (H.obj LP) ⟶ V),
  isChartSmoothEnd ηi LP V μ smooth →
  isChartModulePullbackMap chart.i Ω (H.obj LP) V ω.choose_spec.2.some rG μ →
  ∀ χ : U.cotangentObject hU hS ⟶
      DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk d)),
  isChartConormalCochainModel hS chart hU hP P U I d smooth closed χ →
  let sqCell := chart.overTarget ≪≫ (Bicategory.rightUnitor
    (a := (schemeStack chart.U).toSchPseudofunctor) (b := S.toSchPseudofunctor)
    (chart.toSource.vcomp p)).symm
  (∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
    (J : RelativeDmCotangentPresentationMap P B (schemeStackMap chart.i)
      (𝟙 S.toSchPseudofunctor) sqCell),
    IsIso J.baseMap ∧
    IsTwoCartesian B.source.map (schemeStackMap J.sourceMap) (schemeStackMap chart.i) P.source.map ∧
    chartCochainAt hS chart hU hP P U I d smooth closed χ B J) ∧
  ∀ (C : RelativeDmCotangentPresentation chart.toTarget),
    Nonempty (RelativeDmCotangentPresentationMap P C
      (𝟙 (schemeStack chart.P).toSchPseudofunctor) (𝟙 S.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget) ≪≫
       (Bicategory.rightUnitor (a := (schemeStack chart.P).toSchPseudofunctor)
        (b := S.toSchPseudofunctor) chart.toTarget).symm)) →
    let i := dmCotangentIdentitySquareIso hP hS chart.toTarget P C
    let sm := ((dmStackDerivedPullback (schemeStackMap chart.i) hP hU).mapIso i.symm) ≪≫ smooth
    ∃ (D : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
      (J : RelativeDmCotangentPresentationMap C D (schemeStackMap chart.i)
        (𝟙 S.toSchPseudofunctor) sqCell),
      chartCochainAt hS chart hU hP C U I d sm closed χ D J := by
  refine fun hG dQC hA he rU rG hM hG' smooth closed hc μ hs hμ χ hχ => ?_
  have hd := chartDifferential_canonical hS a chart δ hδ hG dQC hA he
  have hh := chartFlatConormal_sections F hF hStk site hX chart _ dat sameScheme _ rfl hG dQC rU rG hM hG'
  have hq := chartFlatEtaleQuasicoherent F hF hStk site hX chart dat sameScheme _ rfl
  exact chartCochainModel_refine hS chart hU _ a U I _ rU smooth closed hc μ hs _ _ hG dQC
    rG hd hμ hh (hq _) (hq _) χ hχ

end HodgeAtoms.Stack.CotangentLocal
