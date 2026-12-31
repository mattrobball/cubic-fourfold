module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.existsMatchingRoof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.existsMatchingMap.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceRoofWitness

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false in
local notation "FlatRing(" site ")" => StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} site

@[defeq] theorem normalizedChartPoint_eq {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) :
    (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj
      ((map chart.toSource).obj (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ :
        (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)) =
    (schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj
      (normalSheafChartEtaleObject chart) := rfl

attribute [local instance_reducible] schemeChartToBigFlat schemeChartToBigFlatPrefunctor
  Pseudofunctor.CoGrothendieck.map AsSmall.up StackOver.ofSlice SchemeChartEtaleObjectData.toX
  Pseudofunctor.StrongTrans.vcomp Pseudofunctor.ofPresheafMap
  Pseudofunctor.StrongTrans.mkOfOplax Pseudofunctor.StrongTrans.toOplax
  Oplax.StrongTrans.vcomp Oplax.StrongTrans.mkOfOplax Oplax.StrongTrans.toOplax
  Oplax.OplaxTrans.vcomp in
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Normalized slice restrictions and a Picard roof realizing the normalized
conormal map for each additive pushforward give a normalized chart comparison. -/
theorem normalizedChartSliceOfRoof {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p)
    [locX : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (FlatRing(site))))]
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf (FlatRing(site)))) ℤ) :
    letI := chart.isClosedImmersion
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙
      (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let j := inducedFunctor (fun t : SchemeChartEtaleObjectData X => t.object)
    let v : Sheaf.RingedToposMorphism R O :=
      bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf (etaleTopology X) (Type 1) ⋙
        (Functor.whiskeringLeft _ _ _).obj j.op ≅
      sheafToPresheaf ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        site.siteTopology) (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison j qb v.geometric d Z))
      (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let RU := ringCatSheaf (R.over Z.object)
    let EtU := SheafOfModules.{1} RU
    letI := derivedSheafLocallySmall RU
    letI loc : HasDerivedCategory.{1} EtU :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso EtU (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard EtU))
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let hChart := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
    let locP : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      letI := derivedSheafLocallySmall RP
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
    let presentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let chartPresentation :=
      RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hChart hS a
    let omegaModel := @smoothSchemeCotangentDegreeZero S hS chart.P chart.toTarget hP
      chart.smooth (hS.diagonal chart.P chart.toTarget) a locP
    let Ω := omegaModel.choose
    ∀ (hG : ((Scheme.Modules.pullback chart.i).obj Ω).IsQuasicoherent)
      (dQC : chart.i.conormal ⟶ (⟨_, hG⟩ : QuasicoherentSheaf chart.U)),
    let normalized := @normalChartFlatConormalComparison Base F hF hStk site hX S p hS A chart
        presentation chartPresentation locX locP Ω omegaModel.choose_spec.2.some
        v d dat.rEt dat.rFl dat.vA dat.square dat.eEt dat.eFl sameScheme
        chart.i.conormal.property hG dQC loc
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dEt := (Sheaf.moduleDirectImage dat.vA).map (toFlat.map dQC)
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
    letI : res.Additive := ⟨by intros; rfl⟩
    let L := A.cotangentObject hX hS
    let LU := ((SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object).mapDerivedCategory (C₁ := SheafOfModules.{1} (ringCatSheaf R))
      (C₂ := SheafOfModules.{1} (ringCatSheaf (R.over Z.object)))).obj L
    ∀ (data : NormalChartTransitivityData dEt LU) (μ₀ : _), normalized μ₀ → HEq μ₀ data.conormalMap →
    let Oq := O.over q
    let Flq := SheafOfModules.{1} (ringCatSheaf Oq)
    let OU := ringCatSheaf (O.over q)
    letI := derivedSheafLocallySmall OU
    letI : HasDerivedCategory.{1} Flq :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso Flq (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard Flq))
    let resFl := SheafOfModules.overFunctor.{1} (ringCatSheaf O) q
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf O) q).1.2
    letI : resFl.Additive := { map_add := by intros; rfl }
    let trunc := (goodTruncationArrow _).obj Krep
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let t := W.mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let dFl := toFlat.map dQC
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map
      (@Quiver.Hom.op Flq (@ReflQuiver.toQuiver Flq (@catToReflQuiver Flq
        SheafOfModules.instCategory)) (toFlat.obj chart.i.conormal) (toFlat.obj ⟨_, hG⟩) dFl))
    let ad := (SheafOfModules.toSheaf (ringCatSheaf Oq)).mapArrow.obj dual
    let Qchart := abelianQuotientStack (J.over q) ad.left ad.right ad.hom
    ∀ (s : Qchart ⟶ (Over.forget q).op.toPseudofunctor.comp
        (abelianQuotientStack J t.left t.right t.hom)),
    ChartSliceRoofWitness Z.object q R O v dat.rEt dat.rFl dat.vA dat.square
      L Krep dFl dat.eEt dat.eFl data s →
    IsNormalizedChartSlice F hF hStk site hX hS p A a chart dQC Krep s := by
  refine fun dat same => ?_
  have h : same = ((map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ :
        (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)).fiber.2 := Subsingleton.elim _ _
  subst h
  refine fun hG dQC data μ₀ hμ₀ hdata s hs => ?_
  -- Infer the slice localizations from the witness, including its instance arguments.
  have roof := @ChartSliceRoofWitness.existsMatchingRoof
    _ _ _ _ _ _ _ _
    (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
    _ _ (_) (_) (_) (_) _ _ _ _ _
    (_) (_) (_) (_) (_) (_) _ _ _ _ _ _ _ _ _ hs
  refine roof.elim fun s' he => ?_
  refine he.elim fun heq hre => ?_
  refine hre.elim fun ρEt h => h.elim fun ρFl hρ => ?_
  refine IsNormalizedChartSlice.mk ?_
  -- Rewrite the chart point before substituting it into the dependent comparison.
  intro X R O v L trunc W t J additiveK w
  dsimp (config := { proj := false, instances := true, zeta := false, beta := false, iota := false }) only
    [w, inferInstance, normalizedChartPoint_eq F hF hStk chart]
  revert w additiveK J t W trunc L v O R X
  refine fun g g' hg hg' => ?_
  refine (hρ.2.2 g g' hg hg').elim fun lin h => h.elim fun cmp hc => ?_
  set_option backward.isDefEq.respectTransparency true in
  with_implicit
    refine ⟨hG, dQC, ?_⟩
    refine ⟨s', ?_⟩
    refine ⟨rfl, HEq.rfl, ?_, ?_⟩
    · exact heq
    refine ⟨dat.rEt, dat.rFl, dat.eEt, dat.eFl, dat.vA, dat.square, ρEt, ρFl, hρ.1, hρ.2.1, ?_⟩
    refine ⟨lin, cmp, hc.1, ?_⟩
    set_option backward.isDefEq.respectTransparency false in
      with_unfolding_all refine (@NormalChartTransitivityData.existsMatchingMap_iff _ (_) (_) (_) _ _ _ _ _ _ _).mpr ?_
    refine ⟨data, μ₀, ?_, hdata, ?_⟩
    · exact hμ₀
    · have z := hc.2
      exact z
end HodgeAtoms.Stack.CotangentLocal
