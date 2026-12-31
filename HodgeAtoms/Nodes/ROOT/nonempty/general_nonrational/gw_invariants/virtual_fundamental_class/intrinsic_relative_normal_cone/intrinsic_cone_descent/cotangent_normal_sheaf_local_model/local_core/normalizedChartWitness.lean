module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceConormalData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartData.api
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

attribute [local irreducible] Sheaf.moduleDirectImage MonoidalClosed.internalHom SheafOfModules.toSheaf
attribute [-instance] ReflQuiver.toQuiver
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
-- The induced topology on sliceExtension F and the abelian structure on EtU
-- require matching the sheaf instances through StackOver.ofSlice.
set_option backward.isDefEq.respectTransparency false in
/-- A normalized comparison represents a derived morphism for the given
differential, with the chart sections and normalized restrictions. -/
theorem IsNormalizedChartSlice.exists_chartWitness {Base : Scheme.{0}}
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
    chartSliceConormalWitness F hF hStk site hDM hS p A a chart d dat data.conormalMap := by
  refine fun s hs => ?_
  have h := IsNormalizedChartSlice.exists_chartData F hF hStk site hDM hS p A a chart d Krep s hs
  refine h.elim fun dat hd => ⟨dat, hd.1, hd.2.1, ?_⟩
  refine hd.2.2.elim fun data hdata => ⟨data, hdata.1, ?_⟩

  with_reducible_and_instances
    refine @chartSliceConormalWitness.mk Base F hF hStk site locEt hDM S hS p A a chart H d dat _ data.conormalMap ?_
    exact hdata.2

end HodgeAtoms.Stack.CotangentLocal
