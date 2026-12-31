module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.isConormalQuotientAtlasAlong
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.isChartFlatDualPointIdentification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_picard
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_total_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalSheafChartTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientPointModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Presentable.Finite

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "FlatTopology(" F ", " site ")" =>
  (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
    (StackBigFlatSite.siteTopology site)

set_option quotPrecheck false in
local notation "EtaleRing(" F ", " hF ", " hStk ")" =>
  structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of the ambient comparison on a relative embedding chart with
the flat conormal model, its standard chart atlas and its derived-dual Picard roof. -/
@[blueprint "realizes_cone_chart_picard_comparison"]
structure RealizesConeChartPicardComparison {Base : Scheme.{0}}
    {S : StackInGroupoids.{0}}
    (hS : IsAlgebraicStack S)
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    [GrothendieckTopology.HasSheafCompose FlatTopology(F, site)
      (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasSheafify FlatTopology(F, site) AddCommGrpCat.{1}]
    [GrothendieckTopology.WEqualsLocallyBijective FlatTopology(F, site) AddCommGrpCat.{1}]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing(F, hF, hStk))))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    [HasDerivedCategory.{1} (Sheaf FlatTopology(F, site) AddCommGrpCat.{1})]
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    (a : SmoothAtlas S.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p)
    (chartModel : CotangentNormalSheafCharts p (StackOver.ofSlice F hF hStk).toBase)
    (chart : RelativeConeEmbeddingChart p)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ)
    (representativeMap :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      let forgetAb := SheafOfModules.toSheaf (ringCatSheaf (FlatRing(site)))
      let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
      picardStackOfComplex FlatTopology(F, site) additiveK ⟶
        dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS))
    (normalComparison :
      let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
      chartModel.normal.toSchPseudofunctor.CoGrothendieck ⥤
        (dmStackDualPicard F hF hStk site hX v (A.cotangentObject hX hS)).CoGrothendieck) :
    Prop where
  agrees :
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := FlatRing(site)
    let J := FlatTopology(F, site)
    let v := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let L := A.cotangentObject hX hS
    let forgetAb := SheafOfModules.toSheaf (ringCatSheaf O)
    let additiveK := (forgetAb.mapHomologicalComplex (ComplexShape.up ℤ)).obj Krep
    let representativePic := picardStackOfComplex J additiveK
    let Z := normalSheafChartEtaleObject chart
    let q : AsSmall.{1} F.CoGrothendieck := ((schemeChartToBigFlat F) ⋙ AsSmall.up).obj Z
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U :=
      (Z.toX.app ⟨op chart.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 chart.U))) |>.2
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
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
    let conormal : QuasicoherentSheaf chart.U :=
      ⟨(@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion)).obj, chartModel.conormalQC chart⟩
    ∃ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : conormal ⟶ (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ :
        QuasicoherentSheaf chart.U)),
    HEq dQC (⟨chartModel.differential chart⟩ : conormal ⟶ chartModel.cotangent chart) ∧
    let dFlat := toFlat.map dQC
    let dualOn := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map dFlat.op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dualOn
    let Qchart := Stack.abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    let Pchart := (Over.forget q).op.toPseudofunctor.comp representativePic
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
    let FlU := SheafOfModules.{1} OU
    letI := derivedSheafLocallySmall OU
    letI : HasDerivedCategory.{1} FlU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso FlU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard FlU))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.2
    letI : res.Additive := { map_add := by intros; rfl }
    let testChart : Over q ⥤ Over chart.U := normalSheafChartTests F q sameScheme
    let normalFst := TauCeti.Stack.twoFiberProduct.fst.{1, 0} chartModel.projection chart.toSource
    let intoNormal := (chartModel.equivariant chart).φ ≫ normalFst
    let forgetSlice := sliceTotalComparison representativePic q ⋙
      CostructuredArrow.proj (Pseudofunctor.CoGrothendieck.forget representativePic) q
    let JEt := etaleTopology X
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
    let normalizedChartMap := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A
      chart presentation chartPresentation inferInstance locP Ω
      omegaModel.choose_spec.2.some
      v (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose rEt rFl vU square eEt eFl sameScheme
      (chartModel.conormalQC chart) hG dQC locEtU
    ∃ (qEq : chartModel.quotient chart = conormalTranslationQuotient dQC)
      (restrictedLinear : StructureSheafLinearPicardStack (J.over q) Oq Pchart)
      (cmp : Qchart ⟶ Pchart)
      (geometricQuotient : (conormalTranslationQuotient dQC).X.toSchPseudofunctor.CoGrothendieck ≌
        Qchart.CoGrothendieck),
      isConormalQuotientAtlasAlong dQC (conormalTranslationQuotient dQC)
        (qEq ▸ chartModel.atlas chart)
        (𝟙 (StackOver.toOver (conormalTranslationQuotient dQC))) ∧
      (∃ pointModel : conormalQuotientPointModel dQC ad testChart geometricQuotient.functor,
        letI := conormalTranslationGrpObjAdapter
          (⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩ : QuasicoherentSheaf chart.U)
        letI := conormalTranslationAction dQC
        isChartFlatDualPointIdentification F site q sameScheme
          ⟨(Scheme.Modules.pullback chart.i).obj Ω, hG⟩
          (fun V x => pointModel.groupPoints.hom.app (op V) (ULift.up x)) ∧
        isChartFlatDualPointIdentification F site q sameScheme conormal
          (fun V x => pointModel.conePoints.hom.app (op V) (ULift.up x))) ∧
      NormalChartTransitivityData.existsMatchingMap
        (normalChartPicardRoof Z.object q R O v rEt rFl vU square restrictionEt restrictionFl
          L Krep dFlat dualOn restrictedLinear cmp) normalizedChartMap ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map intoNormal ⋙ normalComparison ≅
        (qEq ▸ geometricQuotient.functor :
            (chartModel.quotient chart).X.toSchPseudofunctor.CoGrothendieck ⥤
              Qchart.CoGrothendieck) ⋙
          Pseudofunctor.CoGrothendieck.map cmp ⋙ forgetSlice ⋙
          Pseudofunctor.CoGrothendieck.map representativeMap)

end HodgeAtoms.Stack
