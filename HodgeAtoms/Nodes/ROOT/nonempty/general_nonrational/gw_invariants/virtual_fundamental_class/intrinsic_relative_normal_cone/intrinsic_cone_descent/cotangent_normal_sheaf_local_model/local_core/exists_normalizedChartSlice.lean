module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardNormalizedSlice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartTransitivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceCoefficientProperties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_canonical.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.dm_stack_dual_complex_public.DmStackDualComplex.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceLinearOfRoof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartSliceRoofEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedChartSliceOfRoof
public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

-- Keep the chart and its realization explicit in the dependent arguments of the roof.
set_option quotPrecheck false in
local notation "FlatChart(" F ", " c ")" =>
  ((schemeChartToBigFlat F ⋙ (AsSmall.up : (F).CoGrothendieck ⥤ AsSmall.{1} (F).CoGrothendieck)).obj
    (normalSheafChartEtaleObject c))

set_option quotPrecheck false in
local notation "FlatMap(" F ", " site ", " c ", " same ", " d ")" =>
  ((same ▸ (flatSlice_vectorModuleRealization F site FlatChart(F, c)).choose_spec.choose :
    QuasicoherentSheaf (c).U ⥤ SheafOfModules.{1}
      (ringCatSheaf (((site).structureSheafAsSmall.{0,1,1}).over FlatChart(F, c)))).map d)

set_option quotPrecheck false in
local notation "ChartDataAt(" D ", " c ")" => (D (normalSheafChartEtaleObject c))

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
  CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Every relative embedding chart with its ambient cotangent differential has a
normalized comparison of its dual quotient with the restricted global quotient. -/
theorem exists_normalizedChartSlice {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite _ F (fun T => hF (op T)))
    [locEt : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))]
    [locFl : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))]
    (hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}} (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom (StackOver.ofSlice F hF hStk).X S)
    (A : RelativeDmCotangentPresentation p) (a : SmoothAtlas S.toSchPseudofunctor)
    (chart : RelativeConeEmbeddingChart p) {H : QuasicoherentSheaf chart.U}
    (d : @Scheme.Hom.conormal _ _ chart.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion) ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree chart.U H.obj)
    (hd : IsChartCotangentDifferential hS a chart H.obj d.hom)
    (Krep : CochainComplex (SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1}))) ℤ)
    (hRep : Krep = (DerivedCategory.Q (C := SheafOfModules.{1} (ringCatSheaf
      (site.structureSheafAsSmall.{0, 1, 1})))).objPreimage
        ((DmStackDualComplex F hF hStk site hDM (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
          (derivedSheafMonoidalClosedData (site.structureSheafAsSmall.{0, 1, 1}))).obj
            (op (A.cotangentObject hDM hS)))) :
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let w := (map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)
    let q := (sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj w
    let sameScheme : (AsSmall.down.obj q).base.left = chart.U := w.fiber.2
    let Flq := SheafOfModules.{1} (ringCatSheaf (O.over q))
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map d).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual
    ∃ s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom),
      IsLinearQuotientSlice O q trunc dual s ∧
      (∀ V, (s.app V).toFunctor.IsEquivalence) ∧
      IsNormalizedChartSlice F hF hStk site hDM hS p A a chart d Krep s := by
  let : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
  have finish := @normalizedChartSliceOfRoof Base F hF hStk site hDM S p hS A a chart locEt locFl Krep
  obtain ⟨hG₀, dQC₀, hHeq, hdHeq, hdQC⟩ := exists_chartModelDifferential hS a chart d hd
  subst hHeq
  have hdEq : dQC₀ = d := eq_of_heq hdHeq
  subst d
  -- Transport the whole conclusion once, before forming quotients over the chart.
  have hq : ((sliceExtensionTotalComparison F ⋙ AsSmall.up.{0,1,1}).obj ((map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck))) =
      FlatChart(F, chart) := rfl
  have eqv := congrArg (fun (q : AsSmall.{1} F.CoGrothendieck) =>
    ∀ (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let O := site.structureSheafAsSmall.{0,1,1}
    let trunc := (goodTruncationArrow _).obj Krep
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let J := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    letI : ∀ T : Over Base, IsGroupoid (F.obj ⟨op T⟩) := fun T => hF (op T)
    let Flq := SheafOfModules.{1} (ringCatSheaf (O.over q))
    let toFlat : QuasicoherentSheaf chart.U ⥤ Flq :=
      sameScheme ▸ (flatSlice_vectorModuleRealization F site q).choose_spec.choose
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (toFlat.map dQC₀).op)
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual
    ∃ s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom),
      IsLinearQuotientSlice O q trunc dual s ∧
      (∀ V, (s.app V).toFunctor.IsEquivalence) ∧
      IsNormalizedChartSlice F hF hStk site hDM hS p A a chart dQC₀ Krep s) hq
  refine (Eq.mpr eqv ?_) ((map chart.toSource).obj
      (⟨chart.U, ⟨⟨𝟙 chart.U⟩⟩⟩ : (schemeStack chart.U).toSchPseudofunctor.CoGrothendieck)).fiber.2
  refine fun same₀ => ?_
  let := chart.isClosedImmersion
  let : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf
      ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over
        (normalSheafChartEtaleObject chart).object))) :=
    letI := derivedSheafLocallySmall (ringCatSheaf
      ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over
        (normalSheafChartEtaleObject chart).object))
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  let Flq₀ := SheafOfModules.{1} (ringCatSheaf
     ((site.structureSheafAsSmall.{0,1,1}).over FlatChart(F, chart)))
  let : HasDerivedCategory.{1} Flq₀ :=
    letI := derivedSheafLocallySmall (ringCatSheaf
      ((site.structureSheafAsSmall.{0,1,1}).over FlatChart(F, chart)))
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard _))
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))
      (normalSheafChartEtaleObject chart).object) :=
    (sliceModuleRestriction_exact _ _).1.1
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))
      (normalSheafChartEtaleObject chart).object) :=
    (sliceModuleRestriction_exact _ _).1.2
  have : (SheafOfModules.overFunctor.{1} (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))
      (normalSheafChartEtaleObject chart).object).Additive := ⟨by intros; rfl⟩
  have : PreservesFiniteLimits (SheafOfModules.overFunctor.{1}
      (ringCatSheaf (site.structureSheafAsSmall.{0,1,1})) FlatChart(F, chart)) :=
    (sliceModuleRestriction_exact _ _).1.1
  have : PreservesFiniteColimits (SheafOfModules.overFunctor.{1}
      (ringCatSheaf (site.structureSheafAsSmall.{0,1,1})) FlatChart(F, chart)) :=
    (sliceModuleRestriction_exact _ _).1.2
  have : (SheafOfModules.overFunctor.{1}
      (ringCatSheaf (site.structureSheafAsSmall.{0,1,1})) FlatChart(F, chart)).Additive := ⟨by intros; rfl⟩
  have hv := isCanonicalBigFlatToSmallEtaleRingedTopos_bigFlatToSmallEtaleRingedTopos
    F hF hStk site hDM
  -- Use the same étale topology and sheafification as the normalized differential.
  have hdatAll : ∀ Z : InducedCategory (AlgebraicSpaceEtaleObject ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor))
        (fun A : SchemeChartEtaleObjectData ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) => A.object),
      @ChartSliceData _ _ _ _
        (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
        ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
        (instHasWeakSheafifyOfHasSheafify (etaleTopology
          (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (Type 1)) _
        (structureSheafCommRing ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)) (site.structureSheafAsSmall.{0,1,1})
        (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
        Z.object
        ((schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)).obj Z)
        (@geometricChartComparison _ _ _ _
          (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
          ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
          _ _ (InducedCategory (AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
            (fun A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => A.object)) _
          (inducedFunctor (fun A : SchemeChartEtaleObjectData ((StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) =>
            A.object))
          (@Functor.comp (InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
            (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)) _ _ _ _ _
            (schemeChartToBigFlat F) (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck))
          (@Sheaf.RingedToposMorphism.geometric _ _ _ _
            (etaleTopology (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
            ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology)
            (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
            (site.structureSheafAsSmall.{0,1,1}) (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM))
          (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose Z) _ _ _ _ :=
    fun Z => ((bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose_spec.choose_spec.2 Z).2.some
  obtain ⟨hMiso, hGiso, hGflf, hGdirectflf⟩ :=
    chartSliceCoefficientProperties F hF hStk site hDM
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM) hv
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hDM).choose
      (normalSheafChartEtaleObject chart) hdatAll same₀
      (@Scheme.Hom.conormal _ _ chart.i (@IsImmersion.instOfIsClosedImmersion _ _ _ chart.isClosedImmersion))
      ⟨_, hG₀⟩ hH

  let Z : InducedCategory (AlgebraicSpaceEtaleObject (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor => A.object) :=
    normalSheafChartEtaleObject chart
  -- The explicit localization agrees with the one in the normalization witness.
  refine (@exists_normalizedChartTransitivity Base F hF hStk site hDM S p hS A a chart locEt
    (hdatAll Z) same₀ (letI := derivedSheafLocallySmall (ringCatSheaf
      ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over
        (normalSheafChartEtaleObject chart).object))
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso (SheafOfModules.{1} (ringCatSheaf
      ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over
        (normalSheafChartEtaleObject chart).object))) (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (ringCatSheaf
      ((structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor).over
        (normalSheafChartEtaleObject chart).object)))))) hG₀ dQC₀ hdQC).elim fun data₀ h =>
      h.elim fun μ₀ h => ?_
  have hμ₀ := h.1
  have hdataμ := h.2
  have hRepRoof := hRep
  rw [DmStackDualComplex_obj] at hRepRoof
  -- Form the linear equivalence and retain its roof for the normalization proof.
  have hc := chartSliceRoofEquivalence (normalSheafChartEtaleObject chart).object
      FlatChart(F, chart)
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor) (site.structureSheafAsSmall.{0,1,1})
      (bigFlatToSmallEtaleRingedTopos F hF hStk site hDM)
      ChartDataAt(hdatAll, chart).rEt ChartDataAt(hdatAll, chart).rFl
      ChartDataAt(hdatAll, chart).vA ChartDataAt(hdatAll, chart).square
      (A.cotangentObject hDM hS) Krep FlatMap(F, site, chart, same₀, dQC₀)
      ChartDataAt(hdatAll, chart).eEt ChartDataAt(hdatAll, chart).eFl data₀
      ChartDataAt(hdatAll, chart).hStructEt ChartDataAt(hdatAll, chart).hStructFl
  with_reducible_and_instances
    refine (hc hRepRoof hMiso hGiso hGflf hGdirectflf).elim fun s hs => ?_
  have step := chartSliceLinearOfRoof (site.structureSheafAsSmall.{0,1,1})
      FlatChart(F, chart)
      ((goodTruncationArrow _).obj Krep) FlatMap(F, site, chart, same₀, dQC₀)
      (fun {K₀} {P₀} u => IsNormalizedChartSlice F hF hStk site hDM hS p A a chart dQC₀ Krep u)
  with_reducible_and_instances refine step s hs.1 hs.2.1 ?_
  with_reducible_and_instances
    exact finish (hdatAll Z) same₀ hG₀ dQC₀ data₀ μ₀ hμ₀ hdataμ s hs.2.2
end HodgeAtoms.Stack.CotangentLocal
