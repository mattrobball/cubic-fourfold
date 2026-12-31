module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartChosenModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartOverSchemeCoefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalLiftMate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCochainModelRefinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_qc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardTransposedPush
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceArrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartData.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDataQuotient
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartCotangentChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_module_direct_image_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.geometric_chart_comparison_is_iso
import Mathlib.Combinatorics.Quiver.ReflQuiver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatCochainRefinement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatWitness
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFlatWitness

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

set_option allowUnsafeReducibility true in
attribute [local reducible] CategoryTheory.Arrow.mk CategoryTheory.Functor.mapArrow
attribute [local irreducible] Sheaf.moduleDirectImage SheafOfModules.toSheaf
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify
attribute [local irreducible] normalChartSliceModules in
set_option cleanup.letToHave false in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
-- Identify restriction of the ring sheaf with the ring sheaf of the slice.
set_option backward.isDefEq.respectTransparency false in

/-- Eliminate a flat chart normalization into the two models and their cochain comparisons. -/
theorem chartFlatComparison_refine (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (A₀ : RelativeDmCotangentPresentation p)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    (hU : IsDeligneMumford (schemeStack chart.U))
    (U : RelativeDmCotangentPresentation (chart.toSource.vcomp p))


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
  let RU := ringCatSheaf (EtaleRing chart.U)
  letI := derivedSheafLocallySmall RU
  letI locU : HasDerivedCategory.{1} (SheafOfModules.{1} RU) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} RU) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RU)))
  let RP := ringCatSheaf (EtaleRing chart.P)
  letI := derivedSheafLocallySmall RP
  letI locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} RP) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
  let ω := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
    (hS.diagonal chart.P chart.toTarget) a locP
  let Ω := ω.choose
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
    hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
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
  let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
  let cmp := (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
  let RX := structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
  let O := ringCatSheaf (RX.over Z.object)
  let T : SheafOfModules.{1} O ⥤ SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model
  let res : SheafOfModules.{1} (ringCatSheaf RX) ⥤ SheafOfModules.{1} O :=
    SheafOfModules.overFunctor (ringCatSheaf RX) Z.object
  letI : PreservesFiniteLimits res := (sliceModuleRestriction_exact (ringCatSheaf RX) Z.object).1.1
  letI : PreservesFiniteColimits res := (sliceModuleRestriction_exact (ringCatSheaf RX) Z.object).1.2
  letI : res.Additive := ⟨by intros; rfl⟩
  let dEt := direct.map (toFlat.map dQC)
  let L := A₀.cotangentObject hX hS
  ∀ [loc : HasDerivedCategory.{1} (SheafOfModules.{1} O)]
    (ar : Arrow (SheafOfModules.{1} O)) (har : ar = Arrow.mk dEt)
    (ca : res.mapDerivedCategory.obj L ⟶ DerivedCategory.Q.obj
      ((cochainDoubleFunctor (SheafOfModules.{1} O) (-1)).obj ar)),
  @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A₀ chart P U locX locP Ω ω.choose_spec.2.some
    v cmp dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme M.property hG dQC loc
      (Eq.rec (motive := fun x _ => res.mapDerivedCategory.obj L ⟶ DerivedCategory.Q.obj
        ((cochainDoubleFunctor (SheafOfModules.{1} O) (-1)).obj x)) ca har) →
  let E : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj ar.left
  let V : SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.U)) := model.obj ar.right
  let d : E ⟶ V := model.map ar.hom
  ∀ {result : Prop},
  (∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
        schemeEtaleZariskiModulePresheaf chart.U E)
    (rG : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback chart.i).obj Ω).val ≅ schemeEtaleZariskiModulePresheaf chart.U V),
    @chartFlatConormalWitness Base F hF hStk site hX S p chart v cmp _
    (by apply geometricChartComparison_isIso) dat sameScheme ar.left rU →
    @chartFlatSmoothWitness Base F hF hStk site hX S p chart v cmp _
    (by apply geometricChartComparison_isIso) dat sameScheme G ar.right rG →

  ∀ (lim : PreservesFiniteLimits T) (colim : PreservesFiniteColimits T) (add : T.Additive),
  letI := lim
  letI := colim
  letI := add
  letI : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (ofAlgSpace Z.object.V).toSchPseudofunctor))) := locU
  ∀ b : dmStackDerivedPullback chart.toSource hX hU ≅ res.mapDerivedCategory ⋙ T.mapDerivedCategory,
    @normalChartDerivedPullbackComparison _ hX Z.object locX loc locU _ _ _ lim colim add b →
  let χ := @chartSchemeConormalMap _ _ _ hX hS A₀ chart U locX locU loc _ _ _ lim colim add b ar ca
  let ηi := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
  let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing chart.P))) 0
  ∀ (smooth : (dmStackDerivedPullback (schemeStackMap chart.i) hP hU).obj LP ≅
      (DerivedCategory.singleFunctor _ 0).obj V)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj E)⟦(1 : ℤ)⟧),
  isChartConormalEnd chart.i I E rU closed →
  ∀ (μ : (modulePullback _ _ ηi).obj (H.obj LP) ⟶ V),
  isChartSmoothEnd ηi LP V μ smooth →
  isChartModulePullbackMap chart.i Ω (H.obj LP) V ω.choose_spec.2.some rG μ →
  let sqCell := chart.overTarget ≪≫ (Bicategory.rightUnitor
    (a := (schemeStack chart.U).toSchPseudofunctor) (b := S.toSchPseudofunctor)
    (chart.toSource.vcomp p)).symm
  ((∃ (B : RelativeDmCotangentPresentation (chart.toSource.vcomp p))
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
      chartCochainAt hS chart hU hP C U I d sm closed χ D J) → result) → result := by
  refine fun hG dQC hA he loc ar har => ?_
  subst ar
  refine fun c norm result k => ?_
  unfold normalChartFlatConormalComparison at norm
  with_reducible_and_instances
    have norm := @normalChartConormalComparison.chosenModel _ _ _ hX hS A₀ chart _ U locX _ _ _ loc _ _ _ _ _ c norm
  refine norm.elim fun rU hu => hu.elim fun rG ht => ?_
  refine ht.2.2.elim fun lim hl => hl.elim fun colim hc => hc.elim fun add ha => ?_
  refine ha.elim fun b hb => ?_
  refine hb.2.elim fun sm hm => hm.elim fun cl ht' => ?_
  refine ht'.1.elim fun μ hμ => ?_
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
    hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
  let RU := ringCatSheaf (EtaleRing chart.U)
  letI := derivedSheafLocallySmall RU
  letI locU : HasDerivedCategory.{1} (SheafOfModules.{1} RU) :=
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} RU) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RU)))
  have hi := chart.isClosedImmersion
  refine k rU rG ?_ ?_ lim colim add b hb.1 sm cl ht'.2.1 μ hμ.2 hμ.1 ?_
  · unfold chartFlatConormalWitness
    refine ht.1.elim fun z hz => ⟨z, hz.1, hz.2.trans (heq_of_eq ?_)⟩
    refine congrArg (fun m => m ≫ z.hom) ?_
    ext W x
    exact (conormalLift_app (i := chart.i) W.unop x.down).symm
  · unfold chartFlatSmoothWitness
    exact ht.2.1
  · refine @chartFlatCochain_refine Base F hF hStk site hX S p chart hS a hU U I locU A δ hδ dat sameScheme
      hG dQC hA he rU rG ht.1 ht.2.1 sm cl ht'.2.1 μ hμ.2 hμ.1 _ ?_
    with_reducible_and_instances exact ht'.2.2
end HodgeAtoms.Stack.CotangentLocal
