module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_public.existsAdditiveQuotientPushforward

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

attribute [-instance]
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A normalized comparison represents a derived morphism for the given
differential, with the signed-dual and normalized conormal witnesses. -/
theorem IsNormalizedChartSlice.exists_derived {Base : Scheme.{0}}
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
    let JEt := etaleTopology X
    let two := cochainDoubleFunctor Flq 0 ⋙ DerivedCategory.Q
    let target := (SheafOfModules.overFunctor.{1} (ringCatSheaf O) q).mapArrow.obj trunc
    ∀ (s : Qchart d ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)),
      IsNormalizedChartSlice F hF hStk site hDM hS p A a chart d Krep s →
    ∃ φ : two.obj (dualOf d) ⟶ two.obj target,
      IsDerivedQuotientSlice O q trunc (dualOf d) φ s ∧
    ∃ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U)),
      H = ⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ ∧ HEq dQC d ∧
    ∃ (rEt : Sheaf.RingedToposMorphism R (R.over Z.object))
      (rFl : Sheaf.RingedToposMorphism O (O.over q))
      (eEt : rEt.geometric.L ≅ JEt.overPullback (Type 1) Z.object)
      (eFl : rFl.geometric.L ≅ J.overPullback (Type 1) q)
      (vU : Sheaf.RingedToposMorphism (R.over Z.object) (O.over q))
      (square : Sheaf.RingedToposMorphism.Iso
        (Sheaf.RingedToposMorphism.comp rEt vU) (Sheaf.RingedToposMorphism.comp v rFl))
      (restrictionEt : Sheaf.modulePullback R (R.over Z.object) rEt ≅
        SheafOfModules.overFunctor (ringCatSheaf R) Z.object)
      (restrictionFl : Sheaf.modulePullback O (O.over q) rFl ≅
        SheafOfModules.overFunctor (ringCatSheaf O) q),
      isNormalizedSliceRestriction R Z.object rEt eEt restrictionEt ∧
      isNormalizedSliceRestriction O q rFl eFl restrictionFl ∧
    let normalizedChartMap := @normalChartFlatConormalComparison Base F hF hStk site hDM S p hS A
      chart presentation chartPresentation inferInstance locP Ω
      omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose rEt rFl vU square eEt eFl sameScheme
      conormal.property hG dQC locEtU
    NormalChartTransitivityData.existsMatchingMap
      (fun data => ∃ φ', isNormalChartDualMap Z.object q R O v rEt rFl vU square
        restrictionEt restrictionFl L Krep (toFlat.map dQC) φ' data ∧ HEq φ' φ)
      normalizedChartMap := by
  refine fun s hs => ?_
  obtain ⟨g, hg⟩ := existsAdditiveQuotientPushforward
    (J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
    (goodTruncationArrowMapIso
      (SheafOfModules.toSheaf (ringCatSheaf site.structureSheafAsSmall.{0, 1, 1})) Krep).hom
  obtain ⟨hG, dQC, s', hH, hd, he, rEt, rFl, eEt, eFl, vU, square,
    restrictionEt, restrictionFl, hnEt, hnFl, linear, cmp, hcmp, hm⟩ :=
    hs.normalized g g.toStrongTrans hg HEq.rfl
  have := (sliceModuleRestriction_exact
    (ringCatSheaf (EtaleRing(F, hF, hStk))) (normalSheafChartEtaleObject chart).object).1.2
  have := (sliceModuleRestriction_exact (ringCatSheaf (FlatRing(site)))
    ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj
      ((map chart.toSource).obj ⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩))).1.2
  obtain ⟨data, m, hnorm, hm', _, hsc⟩ :=
    (NormalChartTransitivityData.existsMatchingMap_iff _ _).mp hm
  obtain ⟨φ, hφ, hf⟩ := isNormalChartSliceComparison.exists_dualMap
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsc
  subst H
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq he
  refine ⟨φ, hf, hG, _, rfl, HEq.rfl, rEt, rFl, eEt, eFl, vU, square,
    restrictionEt, restrictionFl, hnEt, hnFl, ?_⟩
  exact (NormalChartTransitivityData.existsMatchingMap_iff _ _).mpr ⟨data, m, hnorm, hm', φ, hφ, HEq.rfl⟩

end HodgeAtoms.Stack.CotangentLocal
