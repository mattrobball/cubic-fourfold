module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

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

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison of the dual quotient on one chart with the restricted quotient of a
global representative is normalized when, after passing to the Picard stack of the
global representative, it is the comparison given by the normalized conormal map, and
when it represents the map of the derived category dual to the normalized conormal map. -/
structure IsNormalizedChartSlice {Base : Scheme.{0}}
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
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ)
    {q₀ : AsSmall.{1} F.CoGrothendieck} {K₀ : LocallyDiscrete (Over q₀)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P₀ : LocallyDiscrete (AsSmall.{1} F.CoGrothendieck)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
    (s : K₀ ⟶ (Over.forget q₀).op.toPseudofunctor.comp P₀) :
    Prop where
  normalized :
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
    let additiveK := (W.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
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
    let Pchart := (Over.forget q).op.toPseudofunctor.comp (picardStackOfComplex J additiveK)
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
    ∀ (g : (PicardStackDiagram.ofArrow J t).Hom
        (PicardStackDiagram.ofArrow J ((goodTruncationArrow _).obj additiveK))
        (quotientPicardRestriction J _) (quotientPicardRestriction J _))
      (g' : abelianQuotientStack J t.left t.right t.hom ⟶ picardStackOfComplex J additiveK),
      IsAdditiveQuotientPushforward J (goodTruncationArrowMapIso W Krep).hom g →
      HEq g' g.toStrongTrans →
    ∃ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U))
      (s' : Qchart dQC ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)),
      H = ⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ ∧ HEq dQC d ∧ HEq s' s ∧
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
    ∃ (restrictedLinear : StructureSheafLinearPicardStack (J.over q) Oq Pchart)
      (cmp : Qchart dQC ⟶ Pchart),
      Nonempty (cmp ≅ s' ≫ (Over.forget q).op.toPseudofunctor.whiskerLeft g') ∧
      NormalChartTransitivityData.existsMatchingMap
        (fun data =>
          normalChartPicardRoof Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
            L Krep (toFlat.map dQC) (dualOf dQC) restrictedLinear cmp data ∧
          isNormalChartSliceComparison Z.object q R O v rEt rFl vU square restrictionEt
            restrictionFl L Krep (toFlat.map dQC) (dualOf dQC) s' data)
        normalizedChartMap

end HodgeAtoms.Stack.CotangentLocal
