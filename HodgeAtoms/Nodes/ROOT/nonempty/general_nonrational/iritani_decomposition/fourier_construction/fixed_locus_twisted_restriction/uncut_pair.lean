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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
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
/-- With compatible absolute and relative presentations, the explicit
smooth comparison preserves both cotangent arrows. -/
theorem bigJFixed_uncut_pair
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
    (ha : F.base = G.base) (hp : P.baseMap = eqToHom (congrArg SmoothAtlas.U ha)) :
    let a := G.base
    let u₀ : ofPresheafHom (yoneda.map (𝟙 a.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => ofPresheafHom s) (yoneda.map_id a.U)) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj a.U)
    let ep := Bicategory.whiskerRightIso u₀ a.map ≪≫
      (Bicategory.leftUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map) ≪≫
      (Bicategory.rightUnitor (a := (schemeStack a.U).toSchPseudofunctor)
        (b := B.toSchPseudofunctor) a.map).symm
    HEq P.baseComm ep →
    ∀ {w : (τ ≫ (g.vcomp h) : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      (f.vcomp h) ≫ 𝟙 (schemeStack S).toSchPseudofunctor}
      (A : RelativeDmCotangentPresentationMap J K τ (𝟙 _) w),
      A.baseMap = eqToHom (congrArg SmoothAtlas.U (hk.trans hj.symm)) →
      HEq (P.comp U.chartComparison) (V.chartComparison.comp A) →
    let H := ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism τ hX hY)
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let η := inducedEtaleRingedToposMorphism τ hX hY
    let p := Ringed (smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
      P.sourceMap P.sourceComm)
    let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
    let D := Ringed (presentationCechMap hX hB G)
    let D' := Ringed (presentationCechMap hY hB F)
    let e := (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    let d := (P.totalSquares hX hY hB hB).1.choose_spec.choose
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
      U.chartComparison.baseMap U.chartComparison.baseComm)
    let L' := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS K.base F.base
      V.chartComparison.baseMap V.chartComparison.baseComm)
    letI := unboundedTotalDirectImageCommShift η
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
    ∃ (hq : HEq q (𝟙 (representedSmoothCech B hB G.base))) (hl : HEq L' L),
    let z := H.map (eqToHom (bigJFixed_site_first U).choose) ≫
      bigJFixed_smooth_map hX hY τ ε ε' p e D D' q d (congrArg (representedSmoothCech B hB) ha) hq L L' hl ≫
      eqToHom (bigJFixed_site_first V).choose.symm
    IsIso z ∧
      H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ z⟦(1 : ℤ)⟧' =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity ∧
      z ≫ V.first = H.map U.first ≫
        (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val := by
  intro a u₀ ep he w W hW hc
  let H := dmStackDerivedPullback τ hX hY
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) G.source hX
  let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) F.source hY
  let η := inducedEtaleRingedToposMorphism τ hX hY
  let l := dmCotangentToCechComposite hX hB hS G J U.chartComparison
  let l' := dmCotangentToCechComposite hY hB hS F K V.chartComparison
  have eq := (relativeCechSquareSourceMap_identityAtlas hB (stackIdentity_isRepresentable B)
    G.base F.base ha P.baseMap hp P.baseComm he).1
  have eq' := eq_of_heq (eq.trans (eqToHom_heq_id_cod _ _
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
  have abs := bigJFixed_absolute_composite_unit h hX hY hB hS τ U V hj hk P ha hp he W hW hc
  let n := (RelativeDmCotangentDescent hX hY hS hS (g.vcomp h) (f.vcomp h) τ (𝟙 _) w J K).val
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
  have res := bigJFixed_chart_explicit hX hY τ
    (I := representedSmoothCech X hX.isAlgebraicStack G.source)
    (J := representedSmoothCech Y hY.isAlgebraicStack F.source)
    ε ε' (Ringed p) (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    h hB hS G.base F.base ha J.base K.base hj hk U.chartComparison.baseMap V.chartComparison.baseMap
    U.chartComparison.baseComm V.chartComparison.baseComm q eq'
    (Ringed (presentationCechMap hX hB G)) (Ringed (presentationCechMap hY hB F))
    (P.totalSquares hX hY hB hB).1.choose_spec.choose _ _ U.transitivity V.transitivity
    (bigJFixed_site_boundary U) (bigJFixed_site_boundary V)
    U.first V.first (asIso l) (asIso l') n (unit _ hm)
    (bigJFixed_smooth_counit g h hX hB hS hs G J.base U.chartComparison.baseMap
      U.chartComparison.baseComm U.atlasLift)
    (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    (bigJFixed_site_first U).choose_spec (bigJFixed_site_first V).choose_spec abs
  dsimp only [ε, ε', η, p, q, n, RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, presentationCechMap, smoothAtlasCechMap,
    representedSmoothCech, cechSiteHasDerivedCategory] at res ⊢
  exact res

end HodgeAtoms.Stack
