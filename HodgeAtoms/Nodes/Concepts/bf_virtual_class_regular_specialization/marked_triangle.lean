module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartFibreEquivalence_of_chosen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_to_small_etale_ringed_topos_choice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_conormal_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.model
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.chartwise_normal_cone_etale_base.chosen_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.native_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.ambient_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.normalized_triangle
public section
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_markedTransport {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{1} E] {M G G' : E} {d : M ⟶ G} {d' : M ⟶ G'}
    (y : G ≅ G') (h : d ≫ y.hom = d')
    {P U I : DerivedCategory.{1} E} (f : P ⟶ U) (g : U ⟶ I)
    (smooth : P ≅ (DerivedCategory.singleFunctor E 0).obj G)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj I ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧) :
    let S := DerivedCategory.singleFunctor E 0
    let π := (DerivedCategory.TStructure.t.truncGEπ (-1)).app I
    Triangle.mk f g (π ≫ closed.hom ≫ (S.map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
        distTriang (DerivedCategory.{1} E) →
      ∃ (smooth' : P ≅ S.obj G')
,
        Triangle.mk f g (π ≫ closed.hom ≫ (S.map d')⟦(1 : ℤ)⟧' ≫ smooth'.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} E) := by
  intro S π ht
  let T := shiftFunctor (DerivedCategory.{1} E) (1 : ℤ)
  refine ⟨smooth ≪≫ S.mapIso y, ?_⟩
  have he : S.map d' ≫ S.map y.inv ≫ smooth.inv = S.map d ≫ smooth.inv := by
    rw [← h, Functor.map_comp, Category.assoc, ← Category.assoc (S.map y.hom),
      ← Functor.map_comp, y.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp]
  change Triangle.mk f g (π ≫ closed.hom ≫ T.map (S.map d') ≫
    T.map (S.map y.inv ≫ smooth.inv)) ∈ _
  rw [← Functor.map_comp, he, Functor.map_comp]
  exact ht

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_markedTriangle {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    ∀ (G : QuasicoherentSheaf chart.U) (δ : chart.i.conormal ⟶ G),
    IsChartCotangentDifferential hS a chart G.obj δ.hom →
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toTarget) hP hS a
    let U := RelativeDmCotangentPresentation.ofSmoothAtlas (f := chart.toSource.vcomp p) hU hS a
    let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap chart.i)
      hU hP.isAlgebraicStack hP.isAlgebraicStack.nonempty_smoothAtlas.some
    let F := normalChartEtaleModule chart.U
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    ∃ (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅
          schemeEtaleZariskiModulePresheaf chart.U (F.obj chart.i.conormal.obj))
        (smooth : D.obj LP ≅ S₀.obj (F.obj G.obj))
        (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj (F.obj chart.i.conormal.obj))⟦(1 : ℤ)⟧),
        isChartEtaleModuleComparison chart.U _ (F.obj chart.i.conormal.obj) r
          (F.map chart.i.conormalObjIsoPullbackKer.inv) ∧
        isChartConormalEnd chart.i I (F.obj chart.i.conormal.obj) r closed ∧
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map (F.map δ.hom))⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) := by
  let RP := ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)
  let := derivedSheafLocallySmall RP
  let locQ : HasDerivedCategory.{1} (SheafOfModules.{1} RP) :=
      MorphismProperty.hasLocalizationOfLocallySmall
        (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
        (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} RP)))
  let := chart.isClosedImmersion
  intro G δ hδ hU hP P U I F EU D LP LI S₀ τ
  obtain ⟨j, hj⟩ := @chartAmbient_changeLocalization X S p chart hS a locP locQ locU
  let : HasDerivedCategory.{1} (SheafOfModules.{1} RP) := locQ
  obtain ⟨Ω, hΩ, model, d₀, hd₀, u, hu⟩ :=
    isChartCotangentDifferential_exists_law (X := X) (S := S) hS a chart G.obj δ.hom hδ
  have hqc : Ω.IsQuasicoherent := by
    let := hΩ.2
    infer_instance
  obtain ⟨rU, μ, smooth, hN, hm, he⟩ := chartSmoothPullback_normalized chart.i hS chart.toTarget
    chart.smooth a Ω hqc model
  obtain ⟨r, closed, hr, hc⟩ := chartClosedConormal_normalized chart.i I
  have h : F.map d₀ ≫ (F.mapIso u.symm).hom =
      F.map δ.hom := by
    change F.map d₀ ≫ F.map u.inv = F.map δ.hom
    rw [← hu, F.map_comp, Category.assoc, ← F.map_comp, u.hom_inv_id, F.map_id,
      Category.comp_id]
  have ht := @chartCotangent_normalized_triangle X S p chart hS a locQ locU Ω model d₀ hd₀ rU μ smooth r closed hN hm he hr hc
  obtain ⟨z, hw⟩ := regularSpecialization_markedTransport (F.mapIso u.symm) h
    (normalChartAmbientCotangentMap hS chart hU hP P U)
    (normalChartImmersionCotangentMap hS chart hU hP U I) smooth closed ht
  refine ⟨r, j ≪≫ z, closed, hr, hc, ?_⟩
  refine CategoryTheory.Pretriangulated.isomorphic_distinguished _ hw _ (Triangle.isoMk _ _ j (Iso.refl _) (Iso.refl _) ?_ ?_ ?_)
  · exact (Category.comp_id _).trans hj.symm
  · simp
  · simp [Category.assoc, ← Functor.map_comp]
    rfl

end HodgeAtoms.Stack
