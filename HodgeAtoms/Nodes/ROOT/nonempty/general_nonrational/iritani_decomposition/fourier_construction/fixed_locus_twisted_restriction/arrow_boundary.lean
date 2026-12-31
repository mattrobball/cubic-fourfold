module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.absolute_composite_unit
public import HodgeAtoms.Nodes.def.stack_layer.smooth_over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.smooth_cotangent_local_model
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.augmentation_pullback

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_boundary.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_counit

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_qc_bounded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_descent.api.ofRingedTopos_eq_unboundedTotalDirectImage_obj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_transitive
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_arrow
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

set_option cleanup.letToHave false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)


attribute [local irreducible] ringedToposTotalLeftPullback unboundedTotalDirectImage
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify

local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
/-- The boundary is natural for any relative chart comparison over the
identity of the common base, independently of absolute chart lifts. -/
theorem bigJFixed_arrow_boundary
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    {K : RelativeDmCotangentPresentation (f.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (V : StackCotangentTransitivityForComposite f h hY hB hS F K)
    (hj : J.base = schemeStackSmoothAtlas S) (hk : K.base = schemeStackSmoothAtlas S)
    {c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 B.toSchPseudofunctor) c)
    (ha : F.base = G.base) :
    let H := ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism τ hX hY)
    let η := inducedEtaleRingedToposMorphism τ hX hY
    let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
      U.chartComparison.baseMap U.chartComparison.baseComm)
    let L' := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS K.base F.base
      V.chartComparison.baseMap V.chartComparison.baseComm)
    letI := unboundedTotalDirectImageCommShift η
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
    ∀ (hq : HEq q (𝟙 (representedSmoothCech B hB G.base))) (hl : HEq L' L),
    let z := bigJFixed_smooth_arrow hX hY hB hB P (congrArg (representedSmoothCech B hB) ha)
      hq L L' hl (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ z⟦(1 : ℤ)⟧' =
      (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity := by
  intro H₀ η₀ q₀ L L' hq hl
  let H := dmStackDerivedPullback τ hX hY
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) G.source hX
  let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) F.source hY
  let η := inducedEtaleRingedToposMorphism τ hX hY
  let l := dmCotangentToCechComposite hX hB hS G J U.chartComparison
  let l' := dmCotangentToCechComposite hY hB hS F K V.chartComparison
  have eq' := eq_of_heq (hq.trans (eqToHom_heq_id_cod _ _
    (congrArg (representedSmoothCech B hB) ha)).symm)
  let p := smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
    P.sourceMap P.sourceComm

  let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
  let A := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  have unit (Z : DerivedCategory (DifferentialStackModules X)) (hZ : PerfectAmplitudeComplex X hX Z) :
      IsIso (A.unit.app (H.obj Z)) := by
    have hM := perfectAmplitudeComplex_dmPullback τ hX hY hZ
    exact relativeDmCotangentUnitIso F hY hB _ 0 (perfectAmplitudeComplex_isLE_zero hY _ hM)
      (perfectAmplitudeComplex_qc_bounded hY _ hM).1 A
  have il : IsIso l := dmCotangentToCechComposite_isIso hX hB hS G J U.chartComparison U.atlasLift
  have il' : IsIso l' := dmCotangentToCechComposite_isIso hY hB hS F K V.chartComparison V.atlasLift
  have hm : PerfectAmplitudeComplex X hX (U.pullback⟦(1 : ℤ)⟧) := by
    rw [U.pullback_eq]
    exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g h hX hB hS hs
      G J.base U.chartComparison.baseMap U.chartComparison.baseComm U.atlasLift
  let idCell := (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) f).trans
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) f).symm
  have hd := (relativeDmCotangent_pasting hX hY hY hB hB hB τ (𝟙 _) (𝟙 _) (𝟙 _) c idCell G F F).2.2 P
  have hval := hd.trans (P.cotangentMap_def hX hY hB hB)
  have hdes : (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val =
      ringedToposCotangentDescendedMap ε ε' η (Ringed p) (Ringed q)
        (Ringed (presentationCechMap hX hB G)) (Ringed (presentationCechMap hY hB F))
        (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
        (P.totalSquares hX hY hB hB).1.choose_spec.choose := by
    dsimp only [ε, ε', η, p, q, RelativeDmCotangentPresentation.cotangentObject,
      relativeCotangentDescentObject.ofRingedTopos, presentationCechMap, smoothAtlasCechMap,
      representedSmoothCech, cechSiteHasDerivedCategory] at hval ⊢
    with_reducible_and_instances exact hval
  rw [hdes]
  dsimp only [H₀, η₀, q₀, L, L', bigJFixed_smooth_arrow]
  have res := bigJFixed_chart_transitive hX hY τ
    (I := representedSmoothCech X hX.isAlgebraicStack G.source)
    (J := representedSmoothCech Y hY.isAlgebraicStack F.source)
    ε ε' (Ringed p) (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    h hB hS G.base F.base ha J.base K.base hj hk U.chartComparison.baseMap V.chartComparison.baseMap
    U.chartComparison.baseComm V.chartComparison.baseComm q eq'
    (Ringed (presentationCechMap hX hB G)) (Ringed (presentationCechMap hY hB F))
    (P.totalSquares hX hY hB hB).1.choose_spec.choose _ _ U.transitivity V.transitivity
    (bigJFixed_site_boundary U) (bigJFixed_site_boundary V)
    U.first V.first (asIso l) (asIso l') (unit _ hm)
    (bigJFixed_smooth_counit g h hX hB hS hs G J.base U.chartComparison.baseMap
      U.chartComparison.baseComm U.atlasLift)
    (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    (bigJFixed_site_first U).choose_spec (bigJFixed_site_first V).choose_spec hq hl
  dsimp only [ε, ε', η, p, q, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, presentationCechMap, smoothAtlasCechMap,
    representedSmoothCech, cechSiteHasDerivedCategory] at res ⊢
  exact res

end HodgeAtoms.Stack
