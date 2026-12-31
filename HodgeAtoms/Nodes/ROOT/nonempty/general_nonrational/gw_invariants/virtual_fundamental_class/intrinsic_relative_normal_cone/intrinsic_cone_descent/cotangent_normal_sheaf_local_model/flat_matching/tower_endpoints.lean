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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_application
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.change_middle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.projection_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_tower
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.chart_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.immersion_descended
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_boundary_map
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
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local instance] cechSiteHasDerivedCategory
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison in
set_option cleanup.letToHave false in
theorem chartTowerTriangle_of_endpoints {U P : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i]
    {T V W Y : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{0}}
    (t : Y ⟶ V) (j : T ⟶ Y) (s : T ⟶ W) (q : W ⟶ V)
    (e : RingedToposMorphism.Iso ((Ringed t).comp (Ringed j)) ((Ringed q).comp (Ringed s)))
    [loc : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing U)))]
    [locP : HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (EtaleRing P)))]
    (εP : Sheaf.RingedToposMorphism (EtaleRing P) (SimplicialSpaceEtaleSite.structureSheaf Y))
    (εB : Sheaf.RingedToposMorphism (EtaleRing U) (SimplicialSpaceEtaleSite.structureSheaf T)) :
    let fp := Ringed j
    let fdP := Ringed t
    let RB := SimplicialSpaceEtaleSite.structureSheaf T
    ∀ (hP : IsDeligneMumford (schemeStack P)) (hU : IsDeligneMumford (schemeStack U)),
    let ηi := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let RU := EtaleRing U
    let RP := EtaleRing P
    let EU := SheafOfModules.{1} (ringCatSheaf RU)
    let τ := DerivedCategory.TStructure.t (C := EU)
    ∀ (cmp : Sheaf.RingedToposMorphism.Iso (εP.comp fp) (ηi.comp εB))
    {M G : EU} (d : M ⟶ G)
    (rU : uliftModulePresheaf.{1} U.ringCatSheaf.obj
      ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap i))
    (closed : (τ.truncGE (-1)).obj
        (@RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc) ≅
      ((DerivedCategory.singleFunctor EU 0).obj M)⟦(1 : ℤ)⟧)
    (smooth : (Sheaf.ringedToposTotalLeftPullback RP RU ηi).obj
        ((unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{1} fdP)) ≅
      (DerivedCategory.singleFunctor _ 0).obj G),
    isChartConormalEnd i I M rU closed → Sheaf.IsLocallySurjective fp.structureMap →
    PreservesFiniteLimits (Sheaf.modulePullback RU RB εB) →
    ChartProjectionTest i fp fdP εP εB cmp d rU smooth →
    let LP := (unboundedTotalDirectImage εP).obj (ringedToposCotangentComplex.{1} fdP)
    let LI := @RelativeDmCotangentPresentation.cotangentObject _ _ _ hU hP.isAlgebraicStack I loc
    let S₀ := DerivedCategory.singleFunctor EU 0
    let D := Sheaf.ringedToposTotalLeftPullback RP RU ηi
    let L := ringedToposTotalLeftPullback _ _ εB
    let R := unboundedTotalDirectImage εB
    let adj := (derivedPullbackDirectImageAdjunction.{1} _ _ εB).derivedAdj
    let adjP := (derivedPullbackDirectImageAdjunction.{1} _ _ εP).derivedAdj
    let Lp := ringedToposCotangentComplex.{1} fdP
    ∀ [hp : IsIso (adjP.counit.app Lp)],
    let i₀ := (ringedToposDerivedPullbackSquareIso εP εB ηi fp cmp).app LP ≪≫
      (ringedToposTotalLeftPullback _ _ fp).mapIso (@asIso _ _ _ _ (adjP.counit.app Lp) hp)
    let bc := ringedToposCotangentBaseChange.{1} ηi fp εP εB (ringedToposIsoSymm cmp)
    ∀ [hb : IsIso bc],
    let k₀ := L.mapIso (@schemeCotangentPresentationIso U P i I loc).symm ≪≫ @asIso _ _ _ _ bc hb
    let α := (ringedInverseImage fp.geometric).map fdP.structureMap
    let β := fp.structureMap
    let boundary := (τ.truncGEπ (-1)).app LI ≫ closed.hom ≫
      (S₀.map d)⟦(1 : ℤ)⟧' ≫ smooth.inv⟦(1 : ℤ)⟧'
    let A := D.obj LP
    let LB := ringedToposCotangentComplex.{1} (Ringed s)
    let m := RingedToposMorphism.squareBaseRingMap fdP (Ringed s) (Ringed q) fp e
    ∀ (f : A ⟶ R.obj LB) (g : R.obj LB ⟶ LI),
    IsIso (Ringed q).structureMap → IsIso (adj.unit.app A) → IsIso (adj.unit.app LI) →
    f = adj.homEquiv A LB (i₀.hom ≫ ringedToposCotangentBaseChange.{1} fdP (Ringed s) (Ringed q) fp e) →
    (∃ (z : (ringedInverseImage (Ringed s).geometric).obj
            (SimplicialSpaceEtaleSite.structureSheaf W) ⟶
            (ringedInverseImage fp.geometric).obj (SimplicialSpaceEtaleSite.structureSheaf Y))
        (hz : z ≫ β = (Ringed s).structureMap), m.val ≫ z = α ∧
        L.map g ≫ k₀.hom = adj.counit.app LB ≫ cotangentIdentityChange (Ringed s).structureMap β z hz) →
    Triangle.mk f g boundary ∈ distTriang (DerivedCategory.{1} EU) := by
  intro fp fdP RB hP hU ηi RU RP EU τ cmp M G d rU I closed smooth hc hs hf test
    LP LI S₀ D L R adj adjP Lp hp i₀ bc hb k₀ α β boundary A LB m f g hq hua hui ha hi
  have hd := chartTowerBoundary (loc := loc) (locP := locP)
    i fp fdP εP εB hP hU cmp d rU I closed smooth hc hs hf test (hp := hp) (hb := hb)
  rw [ha]
  exact chartTowerTriangle_of_boundary t j s q e adj (A := A) (I := LI)
    i₀ k₀ g boundary hq hi hd

end HodgeAtoms.Stack
