module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.etale_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport
public section
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem exists_chartSliceTransitivity {Base : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ T : (Over Base)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over Base))
    (site : @StackBigFlatSite Base F (fun T => hF (op T)))
    (hX : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    {S : StackInGroupoids.{0}}
    {p : (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p)
    (hS : IsAlgebraicStack S) (presentation : RelativeDmCotangentPresentation p)
    (a : SmoothAtlas S.toSchPseudofunctor) :
    letI := chart.isClosedImmersion
    ∀ (G : QuasicoherentSheaf chart.U) (δ : chart.i.conormal ⟶ G),
    IsChartCotangentDifferential hS a chart G.obj δ.hom →
    let X := (StackOver.ofSlice F hF hStk).X.toSchPseudofunctor
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let O := site.structureSheafAsSmall.{0,1,1}
    let K := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology site.siteTopology
    let Z := normalSheafChartEtaleObject chart
    let qb := schemeChartToBigFlat F ⋙ (AsSmall.up : F.CoGrothendieck ⥤ AsSmall.{1} F.CoGrothendieck)
    let q := qb.obj Z
    let A := inducedFunctor (fun a : SchemeChartEtaleObjectData X => a.object)
    let real := flatSlice_vectorModuleRealization F site q
    let v : Sheaf.RingedToposMorphism R O := bigFlatToSmallEtaleRingedTopos F hF hStk site hX
    let d : v.geometric.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj A.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj qb.op :=
      (bigFlatToSmallEtaleRingedTopos_spec F hF hStk site hX).choose
    ∀ (dat : ChartSliceData R O v Z.object q (geometricChartComparison A qb v.geometric d Z)),
    let vU := dat.vA
    ∀ (sameScheme : (AsSmall.down.obj q).base.left = chart.U),
    let toFlat : QuasicoherentSheaf chart.U ⥤ SheafOfModules.{1} (ringCatSheaf (O.over q)) :=
      sameScheme ▸ real.choose_spec.choose
    let dEt := (Sheaf.moduleDirectImage vU).map (toFlat.map δ)
    let E := SheafOfModules.{1} (ringCatSheaf (R.over Z.object))
    let res := SheafOfModules.overFunctor.{1} (ringCatSheaf R) Z.object
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.1
    letI := (sliceModuleRestriction_exact (ringCatSheaf R) Z.object).1.2
    letI : res.Additive := ⟨by intros; rfl⟩
    ∀ [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf R))] [HasDerivedCategory.{1} E],
    Nonempty (NormalChartTransitivityData dEt
      ((res.mapDerivedCategory (C₂ := E)).obj (presentation.cotangentObject hX hS))) := by
  refine fun G δ hδ dat sameScheme locX locE => ?_
  letI := chart.isClosedImmersion
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
  let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
  let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
    hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
  let r (W : Scheme.{0}) := ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)
  let loc (W : Scheme.{0}) : HasDerivedCategory.{1} (SheafOfModules.{1} (r W)) :=
    letI := derivedSheafLocallySmall (r W)
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (r W))))
  letI := loc chart.P
  letI := loc chart.U
  obtain ⟨x, y, he⟩ := exists_chartFlatEtaleArrow F hF hStk site hX chart G δ dat sameScheme
  obtain ⟨b, k, ht⟩ := chartCotangent_distinguished chart hS a G δ hδ
  obtain ⟨b', k', ht'⟩ := distinguished_conormal_transport x y he
    (normalChartAmbientCotangentMap hS chart hU hP P U)
    (normalChartImmersionCotangentMap hS chart hU hP U I) b k ht
  exact NormalChartTransitivityData.exists_of_chart_triangle hX hS presentation chart P U I _ b' k' ht'

end HodgeAtoms.Stack.CotangentLocal
