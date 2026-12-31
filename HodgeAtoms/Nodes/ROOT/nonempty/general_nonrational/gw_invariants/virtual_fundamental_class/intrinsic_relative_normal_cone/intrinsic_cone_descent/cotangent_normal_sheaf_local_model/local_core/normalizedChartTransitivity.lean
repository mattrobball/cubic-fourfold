module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.chart_slice_data_public.ChartSliceData

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.normalizedSliceMu.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.flatSliceData.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Opposite
open scoped Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

theorem NormalChartTransitivityData.realizes.exists {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{1} E] {M G : E} {d : M ⟶ G} {L : DerivedCategory.{1} E}
    {α : Type 1} {n : α → Prop} (h : NormalChartTransitivityData.realizes d L n)
    (hn : ∃ μ, n μ) : ∃ data : NormalChartTransitivityData d L, ∃ μ, n μ ∧ HEq μ data.conormalMap := by
  obtain ⟨μ, hμ⟩ := hn
  obtain ⟨data, he⟩ := h.witness μ hμ
  exact ⟨data, μ, hμ, he⟩

end HodgeAtoms.Stack

namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- The normalized conormal map on a chart comes with transitivity data on the slice. -/
theorem exists_normalizedChartTransitivity {Base : Scheme.{0}}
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
      (structureSheafCommRing (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor)))] :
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
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    ∀ [loc : HasDerivedCategory.{1} E],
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
      IsChartCotangentDifferential hS a chart
        ((Scheme.Modules.pullback chart.i).obj Ω) dQC.hom →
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
    ∃ (data : NormalChartTransitivityData dEt LU), ∃ μ, normalized μ ∧ HEq μ data.conormalMap := by
  refine fun dat sameScheme loc hG dQC hd => ?_
  have hμ := @exists_normalizedConormalComparison_of_chartSliceData Base F hF hStk site hX S p hS A a chart
    locX dat sameScheme loc hG dQC hd
  refine NormalChartTransitivityData.realizes.exists ?_ hμ
  with_reducible_and_instances
    refine @normalChartFlatConormalComparison.exists_slice_data Base F hF hStk site hX S p hS A chart
      ?_ ?_ locX ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ loc

end HodgeAtoms.Stack.CotangentLocal
