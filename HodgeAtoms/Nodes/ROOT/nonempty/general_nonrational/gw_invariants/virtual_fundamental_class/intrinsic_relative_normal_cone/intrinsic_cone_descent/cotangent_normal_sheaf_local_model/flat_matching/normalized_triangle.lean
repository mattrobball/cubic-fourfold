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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_triangle
public section
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
theorem chartCotangent_normalized_triangle {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (chart : RelativeConeEmbeddingChart p) (hS : IsAlgebraicStack S)
    (a : SmoothAtlas S.toSchPseudofunctor)
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.P).toSchPseudofunctor)))]
    [locU : HasDerivedCategory.{1} (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor)))] :
    letI := chart.isClosedImmersion
    let hU : IsDeligneMumford (schemeStack chart.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.U)
    let hP : IsDeligneMumford (schemeStack chart.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj chart.P)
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
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ (Ω : chart.P.Modules)
      (model : uliftModulePresheaf.{1} chart.P.ringCatSheaf.obj Ω.val ≅
        schemeEtaleZariskiModulePresheaf chart.P E)
      (d₀ : chart.i.conormal.obj ⟶ (Scheme.Modules.pullback chart.i).obj Ω),
    @IsSmoothChartConormalDifferential S hS chart.P chart.U chart.toTarget hP a locP chart.i chart.isClosedImmersion Ω model d₀ →
    let N := (Scheme.Modules.pullback chart.i).obj Ω
    let G := F.obj N
    let M := F.obj chart.i.conormal.obj
    ∀ (rU : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf chart.U G)
      (μ : (Sheaf.modulePullback _ _ g).obj E ≅ G)
      (smooth : D.obj LP ≅ S₀.obj G)
      (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf chart.U M)
      (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj M)⟦(1 : ℤ)⟧),
    isChartEtaleModuleComparison chart.U N G rU (𝟙 G) →
    isChartModulePullbackMap chart.i Ω E G model rU μ.hom →
    isChartSmoothEnd g LP G μ.hom smooth →
    isChartEtaleModuleComparison chart.U _ M r (F.map chart.i.conormalObjIsoPullbackKer.inv) →
    isChartConormalEnd chart.i I M r closed →
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map (F.map d₀))⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) := by
  let := chart.isClosedImmersion
  intro hU hP P U I F EU D LP LI S₀ τ E g Ω model d₀ hd N G M rU μ smooth r closed hN hm he hr hc
  let Z := Spec (.of (ULift.{0} ℤ))
  let k := specULiftZIsTerminal.from chart.P
  let hZ := schemeStack_isDeligneMumford Z
  let Aabs := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap k) hP
    hZ.isAlgebraicStack hZ.isAlgebraicStack.nonempty_smoothAtlas.some
  let hterm := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose
  let ecell := (smoothChartAbsoluteDerivationTerminal chart.toTarget).choose_spec.some
  with_reducible_and_instances
    refine @chartTriangle_of_absolute X S p chart hS a locP locU M G (F.map d₀) r μ.hom smooth closed
      he hc Z specULiftZIsTerminal k hZ Aabs hterm ecell ?_
  intro z hz

  have hh := @chartZariski_evaluation S hS chart.P chart.toTarget hP chart.smooth
    (hS.diagonal chart.P chart.toTarget) a locP Ω chart.U chart.i chart.isClosedImmersion
    model
  with_reducible_and_instances
    have h1 := hh z hz
    have h2 := h1 d₀ hd
    have h3 := h2 rU μ.hom r hN hm hr
    exact h3


end HodgeAtoms.Stack.CotangentLocal
