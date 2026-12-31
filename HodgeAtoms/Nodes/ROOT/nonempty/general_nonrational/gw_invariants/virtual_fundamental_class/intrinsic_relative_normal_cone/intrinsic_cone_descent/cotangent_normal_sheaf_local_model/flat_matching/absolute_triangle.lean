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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.absolute_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.zariski_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_counit
public noncomputable section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory
open CategoryTheory.Pretriangulated
open CategoryTheory Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open CategoryTheory.Sheaf
open scoped AlgebraicGeometry
attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W



attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartTriangle_of_absolute {X S : StackInGroupoids.{0}}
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
    let EU := SheafOfModules.{1} (ringCatSheaf
        (structureSheafCommRing (schemeStack chart.U).toSchPseudofunctor))
    let D := dmStackDerivedPullback (schemeStackMap chart.i) hP hU
    let LP := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hS P locP
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I locU
    let S₀ := DerivedCategory.singleFunctor EU 0
    let τ := DerivedCategory.TStructure.t (C := EU)
    let E := (@DerivedCategory.homologyFunctor _ _ _ locP 0).obj LP
    let g := inducedEtaleRingedToposMorphism (schemeStackMap chart.i) hP hU
    ∀ {M G : EU} (d : M ⟶ G)
      (r : uliftModulePresheaf.{1} chart.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback chart.i).obj chart.i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf chart.U M)
      (μ : (Sheaf.modulePullback _ _ g).obj E ⟶ G)
      (smooth : D.obj LP ≅ S₀.obj G)
      (closed : (τ.truncGE (-1)).obj LI ≅ (S₀.obj M)⟦(1 : ℤ)⟧),
    isChartSmoothEnd g LP G μ smooth →
    isChartConormalEnd chart.i I M r closed →
    ∀ (T : Scheme.{0}) (_ht : IsTerminal T) (k : chart.P ⟶ T)
      (hZ : IsDeligneMumford (schemeStack T))
      (Aabs : RelativeDmCotangentPresentation (schemeStackMap k))
      (hterm : S.toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (ecell : 𝟙 (schemeStack chart.P).toSchPseudofunctor ≫ schemeStackMap k ≅ chart.toTarget ≫ hterm),
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap k) hZ hP
    let m := (@dmCotangentPresentationIso (schemeStack chart.P) (schemeStack T) hP hZ
        (schemeStackMap k) Aabs locP).hom ≫
      (dmDerivedPullbackIdentityIso (schemeStack chart.P) hP).inv.app
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hP hZ.isAlgebraicStack Aabs locP) ≫
      (@RelativeDmCotangentDescent (schemeStack chart.P) (schemeStack T) (schemeStack chart.P) S
        hP hP hZ.isAlgebraicStack hS (schemeStackMap k) chart.toTarget (𝟙 _) hterm ecell Aabs P locP locP).val
    let H := @DerivedCategory.homologyFunctor _ _ _ locP 0
    let B := (sheafDifferentialPair φ.structureMap).1
    let γ := H.map (DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique φ.structureMap).choose) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app B
    (∀ (z : B ⟶ E), γ ≫ z = H.map m →
      ∀ (W : chart.P.Opens) (x : Γ(chart.i.ker.sheaf,W)),
      let Y := OpenAt chart.U (chart.i ⁻¹ᵁ W)
      let q := (exists_chartPullbackPoint chart.i W).choose
      (μ.val.app (op Y)).hom (modulePullbackPointValue g E q
        ((z.val.app (op (OpenAt chart.P W))).hom ((sheafDifferentialPair φ.structureMap).2.d
          (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism chart.P)).hom.app
            (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (chart.i.ker.sheafι.app W x)))))) =
      (d.val.app (op Y)).hom
        (cast (etaleZariskiDirectImage_obj_eq_top chart.U M (chart.i ⁻¹ᵁ W))
          (r.hom.app (op (chart.i ⁻¹ᵁ W)) (ULift.up (chart.i.pullbackSections chart.i.ker.sheaf W x))))) →
        Triangle.mk (normalChartAmbientCotangentMap hS chart hU hP P U)
          (normalChartImmersionCotangentMap hS chart hU hP U I)
          ((τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
            (S₀.map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧') ∈
          distTriang (DerivedCategory.{1} EU) := by

  let := chart.isClosedImmersion
  intro hU hP P U I EU D LP LI S₀ τ E g M G d r μ smooth closed hs hc
    T ht k hZ Aabs hterm ecell φ m H B₀ γ hsec
  let e := chart.overTarget ≪≫
    (Bicategory.rightUnitor (a := (schemeStack chart.U).toSchPseudofunctor)
      (b := S.toSchPseudofunctor) (chart.toSource.vcomp p)).symm
  refine (relativeDmCotangentCartesianBaseLift (f := chart.toTarget)
    (f' := chart.toSource.vcomp p) P chart.i e).elim fun B hB => ?_
  refine hB.elim fun F hF => ?_
  refine hF.elim fun hb h => ?_
  have trans := chartCotangentMaps_changePresentation hS chart hU hP P U I B
  let j := dmCotangentIdentitySquareIso hU hS (chart.toSource.vcomp p) U B
  have htower := @chartTriangle_of_projection X S p chart hS a locP locU M G d r smooth closed
    hc B hb F h.1 h.2.1 h.2.2
  extract_lets +merge +useContext -descend at htower
  refine distinguished_of_middle_iso j trans.1 trans.2 (htower ?_)
  rename_i fp fdP εP εB ηi Hsq cmp
  let := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.P) hP.isAlgebraicStack P.source)
  let := cechSiteHasDerivedCategory (representedSmoothCech (schemeStack chart.U) hU.isAlgebraicStack B.source)
  have hcounit := chartAbsolute_counit hP hZ hS ht Aabs P hterm ecell
  refine hcounit.elim fun ρ hr => ?_
  refine hr.elim fun δ hρ => ?_
  exact chartProjectionTest_of_counit chart.i fp fdP εP εB cmp d r smooth
    φ m μ ρ δ hρ hs hsec

end HodgeAtoms.Stack
