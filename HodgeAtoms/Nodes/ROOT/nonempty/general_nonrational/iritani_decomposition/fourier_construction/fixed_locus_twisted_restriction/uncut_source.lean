module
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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.site_first.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)


attribute [local irreducible] ringedToposTotalLeftPullback unboundedTotalDirectImage
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify

local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
/-- Pull the obstruction triangle across a compatible atlas, with the
last square expressed using the prescribed absolute descent. -/
theorem bigJFixed_uncut_source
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
    (ha : F.base = G.base) (hp : P.baseMap = eqToHom (congrArg SmoothAtlas.U ha))
    {M N : DerivedCategory (DifferentialStackModules X)}
    (hm : PerfectAmplitudeComplex X hX M) (hn : PerfectAmplitudeComplex X hX N)
    (r : M ⟶ J.cotangentObject hX hS) (z : N ⟶ G.cotangentObject hX hB)
    (o : M ⟶ N) (v : U.pullback⟦(1 : ℤ)⟧ ⟶ M⟦(1 : ℤ)⟧)
    (ht : Triangle.mk o (z ≫ U.transitivity) v ∈ distTriang _)
    (hv : v ≫ r⟦(1 : ℤ)⟧' = -U.first⟦(1 : ℤ)⟧') :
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

    let H := dmStackDerivedPullback τ hX hY
    let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) G.source hX
    let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
      (stackIdentity_isRepresentable Y) F.source hY
    let η := inducedEtaleRingedToposMorphism τ hX hY
    let T := Str (representedSmoothCech B hB G.base)
    let T₀ := Str (representedSmoothCech (schemeStack S) hS J.base)
    let R' := Str (representedSmoothCech Y hY.isAlgebraicStack F.source)
    let t := Ringed (smoothAtlasCechMap h hB hS J.base G.base U.chartComparison.baseMap
      U.chartComparison.baseComm)
    let p := Ringed (smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
      P.sourceMap P.sourceComm)
    let q := Ringed (smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm)
    let D := Ringed (presentationCechMap hX hB G)
    let D' := Ringed (presentationCechMap hY hB F)
    let w := (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    let d := (P.totalSquares hX hY hB hB).1.choose_spec.choose
    let l := dmCotangentToCechComposite hX hB hS G J U.chartComparison
    let l' := dmCotangentToCechComposite hY hB hS F K V.chartComparison
    ∀ (n : H.obj (J.cotangentObject hX hS) ⟶ K.cotangentObject hY hS),
      (∀ (F₂ : RingedToposMorphism T R') (q₂ : RingedToposMorphism T T)
        (d₂ : RingedToposMorphism.Iso (D.comp p) (q₂.comp F₂))
        (l₂ : K.cotangentObject hY hS ⟶ (unboundedTotalDirectImage ε').obj
          (ringedToposCotangentComplex.{1} (t.comp F₂))),
        HEq D' F₂ → HEq q q₂ → HEq d d₂ → HEq l' l₂ →
        ∃ iq : RingedToposMorphism.Iso q₂ (RingedToposMorphism.id _),
          let σ := ringedToposIsoSymm (d₂.trans ((ringedToposCompWhiskerFirstIso iq F₂).trans
            (RingedToposMorphism.leftUnitor F₂)))
          let δ := (RingedToposMorphism.associator t D p).trans
            (ringedToposIsoSymm ((RingedToposMorphism.leftUnitor (t.comp F₂)).trans
              (ringedToposCompWhiskerSecondIso t σ)))
          n ≫ l₂ = H.map l ≫ ringedToposCotangentDescendedMap ε ε' η p
            (RingedToposMorphism.id T₀) (t.comp D) (t.comp F₂) w δ) →
      ∃ j : V.pullback⟦(1 : ℤ)⟧ ⟶ (H.obj M)⟦(1 : ℤ)⟧,
        Triangle.mk (H.map o) ((H.map z ≫
          ringedToposCotangentDescendedMap ε ε' η p q D D' w d) ≫ V.transitivity) j ∈
            distTriang _ ∧ j ≫ (H.map r ≫ n)⟦(1 : ℤ)⟧' = -V.first⟦(1 : ℤ)⟧' := by
  refine fun he n abs => ?_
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
  exact bigJFixed_chart_source
    (B := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack G.source))
    (B' := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech Y hY.isAlgebraicStack F.source))
    ε ε' η (Ringed p) (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    h hB hS G.base F.base ha J.base K.base hj hk U.chartComparison.baseMap V.chartComparison.baseMap
    U.chartComparison.baseComm V.chartComparison.baseComm q eq'
    (Ringed (presentationCechMap hX hB G)) (Ringed (presentationCechMap hY hB F))
    (P.totalSquares hX hY hB hB).1.choose_spec.choose _ _ U.transitivity V.transitivity
    (bigJFixed_site_boundary U) (bigJFixed_site_boundary V)
    U.first V.first r z o v ht hv (asIso l) (asIso l') n (unit _ hm) (unit _ hn)
    (bigJFixed_smooth_counit g h hX hB hS hs G J.base U.chartComparison.baseMap
      U.chartComparison.baseComm U.atlasLift)
    (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    (bigJFixed_site_first U).choose_spec (bigJFixed_site_first V).choose_spec abs

end HodgeAtoms.Stack
