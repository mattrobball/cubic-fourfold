module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDerivedWitness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_comparison_public.normalChartConormalComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.signedDualMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.recoverChartSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedStructure
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

attribute [-instance] ReflQuiver.toQuiver
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A normalized comparison represents a derived morphism for the given
differential, with the chart sections and normalized restrictions. -/
theorem IsNormalizedChartSlice.exists_chartData {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ) :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := FlatRing(site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hDM
    let L := A.cotangentObject hDM hS
    let trunc := (goodTruncationArrow _).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let w := (map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)
    let q := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj w
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U := w.fiber.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let conormal := @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)
    let Z := normalSheafChartEtaleObject chart
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let presentation := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP chart.smooth
      (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    let dualOf {H' : QuasicoherentSheaf chart.U} (d' : conormal ⟶ H') := Arrow.mk
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d').op)
    let Qchart {H' : QuasicoherentSheaf chart.U} (d' : conormal ⟶ H') :=
      let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj (dualOf d')
      abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let RU := ringCatSheaf (R.over Z.object)
    let EtU := SheafOfModules.{1} RU
    letI := derivedSheafLocallySmall RU
    letI locEtU : HasDerivedCategory.{1} EtU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
    let restrictEt := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
    letI : restrictEt.Additive := { map_add := by intros; rfl }
    let OU := ringCatSheaf (O.over q)
    letI := derivedSheafLocallySmall OU
    letI : HasDerivedCategory.{1} Flq :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso Flq (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard Flq))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.2
    letI : res.Additive := { map_add := by intros; rfl }
    ∀ (s : Qchart d ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)),
      IsNormalizedChartSlice F hF hStk site hDM hS p A a chart d Krep s →
    let chartMap := geometricChartComparison
      (inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object))
      (schemeChartToBigFlat F ⋙ AsSmall.up.{0,1,1}) v.geometric
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose Z
    ∃ dat : ChartSliceData R O v Z.object q chartMap,
    isNormalizedSliceRestriction R Z.object dat.rEt dat.eEt dat.hModuleEt ∧
      isNormalizedSliceRestriction O q dat.rFl dat.eFl dat.hModuleFl ∧
    ∃ data : NormalChartTransitivityData ((Sheaf.moduleDirectImage dat.vA).map (toFlat.map d))
        ((restrictEt.mapDerivedCategory (C₂ := EtU)).obj L),
      isNormalChartSliceComparison Z.object q R O v dat.rEt dat.rFl dat.vA dat.square dat.hModuleEt dat.hModuleFl
        L Krep (toFlat.map d) (dualOf d) s data ∧
    ∃ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U)),
      H = ⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ ∧ HEq dQC d ∧
    let normalizedChartMap := @normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      chart presentation chartPresentation inferInstance locP Ω
      omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme
      conormal.property hG dQC locEtU
    ∃ mMap, normalizedChartMap mMap ∧ HEq mMap data.conormalMap := by
  refine fun s hs => ?_
  have he := IsNormalizedChartSlice.exists_comparison F hF hStk site hDM hS p A a chart d Krep s hs
  refine he.elim fun rEt h1 => h1.elim fun rFl h2 => h2.elim fun eEt h3 => h3.elim fun eFl h4 => ?_
  refine h4.elim fun vU h5 => h5.elim fun square h6 => h6.elim fun reu h7 => h7.elim fun rfu h8 => ?_
  refine h8.2.2.elim fun data h9 => h9.2.elim fun hG h10 => h10.elim fun dQC h11 => ?_
  refine h11.2.2.elim fun m hn => ?_
  have norm := hn.1
  refine norm.elim fun modelM hh₁ => hh₁.elim fun modelG hh₂ => ?_
  refine hh₂.1.elim fun mm hm => ?_
  have fm := hm.1
  with_reducible_and_instances
    have hsct := @isChartFlatModuleModel.exists_sections Base F hF hStk site hDM S p chart
      _ _ _ _ _ _ _ _ _ _ _ _ _ fm
  refine hsct.elim fun tEt ht => ht.elim fun tFl hw => ?_
  with_reducible_and_instances
    have he₁ := isNormalizedSliceRestriction_structure (EtaleRing(F,hF,hStk)) (normalSheafChartEtaleObject chart).object rEt eEt reu h8.1
  have hf₁ := isNormalizedSliceRestriction_structure (FlatRing(site)) ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map chart.toSource).obj ⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩)) rFl eFl rfu h8.2.1
  refine Exists.intro ?_ ?_
  case refine_1 =>
    with_reducible_and_instances refine ChartSliceData.mk.{1} rEt rFl eEt eFl vU square ?_ ?_ ?_ ?_ ?_ ?_ ?_ reu rfu
    · exact tEt
    · exact tFl
    · exact he₁
    · exact hf₁
    · exact hw.1
    · exact hw.2.1
    · exact hw.2.2
  dsimp -zeta only [ChartSliceData.rEt, ChartSliceData.rFl, ChartSliceData.eEt, ChartSliceData.eFl,
    ChartSliceData.vA, ChartSliceData.square, ChartSliceData.hModuleEt, ChartSliceData.hModuleFl] at h8 ⊢
  with_reducible_and_instances exact h8
end HodgeAtoms.Stack.CotangentLocal
