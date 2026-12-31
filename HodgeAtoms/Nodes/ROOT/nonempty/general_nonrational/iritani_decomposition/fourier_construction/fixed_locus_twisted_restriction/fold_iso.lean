module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_iso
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
/-- A fold over the same base induces an isomorphism on the smooth
coefficient. Only the original presentation needs a transitivity tower. -/
theorem bigJFixed_fold_iso
    {X Y B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B} {f : StackInGroupoids.Hom Y B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S)) (hs : IsSmoothOver ⟨B,h⟩)
    (τ : StackInGroupoids.Hom Y X)
    {G : RelativeDmCotangentPresentation g} {F : RelativeDmCotangentPresentation f}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    {c : (τ ≫ g : Y.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f ≫ 𝟙 B.toSchPseudofunctor}
    (P : RelativeDmCotangentPresentationMap G F τ (𝟙 B.toSchPseudofunctor) c)
    (ha : F.base = G.base) :
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let p := Ringed (smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
      P.sourceMap P.sourceComm)
    let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
    let D := Ringed (presentationCechMap hX hB G)
    let D' := Ringed (presentationCechMap hY hB F)
    let e := (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    let d := (P.totalSquares hX hY hB hB).1.choose_spec.choose
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
      U.chartComparison.baseMap U.chartComparison.baseComm)
    ∀ (hq : HEq q (𝟙 (representedSmoothCech B hB G.base)))
      (L' : DerivedCategory (SheafOfModules.{1} (TauCeti.SheafOfModules.ringCatSheaf
        (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech B hB F.base))))) (hl : HEq L' L),
    IsIso (bigJFixed_smooth_map hX hY τ ε ε' p e D D' q d
      (congrArg (representedSmoothCech B hB) ha) hq L L' hl) := by
  intro ε ε' p q D D' e d L hq L' hl
  let H := dmStackDerivedPullback τ hX hY
  let A := (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  have unit (Z : DerivedCategory (DifferentialStackModules X)) (hZ : PerfectAmplitudeComplex X hX Z) :
      IsIso (A.unit.app (H.obj Z)) := by
    have hM := perfectAmplitudeComplex_dmPullback τ hX hY hZ
    exact relativeDmCotangentUnitIso F hY hB _ 0 (perfectAmplitudeComplex_isLE_zero hY _ hM)
      (perfectAmplitudeComplex_qc_bounded hY _ hM).1 A
  have hm : PerfectAmplitudeComplex X hX (U.pullback⟦(1 : ℤ)⟧) := by
    rw [U.pullback_eq]
    exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g h hX hB hS hs
      G J.base U.chartComparison.baseMap U.chartComparison.baseComm U.atlasLift
  rw [(bigJFixed_site_first U).choose] at hm
  exact bigJFixed_smooth_iso hX hY τ ε ε' p e D D' q d
    (congrArg (representedSmoothCech B hB) ha) hq L L' hl (unit _ hm)
    (bigJFixed_smooth_counit g h hX hB hS hs G J.base U.chartComparison.baseMap
      U.chartComparison.baseComm U.atlasLift)
end HodgeAtoms.Stack
