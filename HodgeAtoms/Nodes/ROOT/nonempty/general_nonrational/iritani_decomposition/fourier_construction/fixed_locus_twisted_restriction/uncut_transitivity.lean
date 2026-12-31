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

public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)


attribute [local irreducible] ringedToposCotangentComplex ringedToposTotalLeftPullback
attribute [local instance 1200] CategoryTheory.instHasWeakSheafifyOfHasSheafify

/-- The uncut pullback identification can be chosen to respect the canonical
transitivity arrow and the prescribed cotangent descent map. -/
theorem bigJFixed_uncut_transitivity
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

      ∃ i : (dmStackDerivedPullback τ hX hY).obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧,
      (dmStackDerivedPullback τ hX hY).map U.transitivity ≫ i.hom =
        (RelativeDmCotangentDescent hX hY hB hB g f τ (𝟙 _) c G F).val ≫ V.transitivity := by
  intro a u₀ ep he
  have eq := (relativeCechSquareSourceMap_identityAtlas hB (stackIdentity_isRepresentable B)
    G.base F.base ha P.baseMap hp P.baseComm he).1
  have eq' := eq_of_heq (eq.trans (eqToHom_heq_id_cod _ _
    (congrArg (representedSmoothCech B hB) ha)).symm)
  let p := smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
    P.sourceMap P.sourceComm

  let q := smoothAtlasCechMap (𝟙 B.toSchPseudofunctor) hB hB G.base F.base P.baseMap P.baseComm
  have hU : PerfectAmplitudeComplex X hX (U.pullback⟦(1 : ℤ)⟧) := by
    rw [U.pullback_eq]
    exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g h hX hB hS hs
      G J.base U.chartComparison.baseMap U.chartComparison.baseComm U.atlasLift
  have hV : PerfectAmplitudeComplex Y hY (V.pullback⟦(1 : ℤ)⟧) := by
    rw [V.pullback_eq]
    exact perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne f h hY hB hS hs
      F K.base V.chartComparison.baseMap V.chartComparison.baseComm V.atlasLift
  refine bigJFixed_uncut_arrow hX hY hB τ G F P _ _ hU hV U.transitivity V.transitivity ?_
  let ε := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) G.source hX
  let ε' := relativeCotangentAugmentation hY.isAlgebraicStack (𝟙 Y.toSchPseudofunctor)
    (stackIdentity_isRepresentable Y) F.source hY
  let η := inducedEtaleRingedToposMorphism τ hX hY
  have H := bigJFixed_chart_mate
    (B := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack G.source))
    (B' := SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech Y hY.isAlgebraicStack F.source))
    ε ε' η (Ringed p) (P.totalSquares hX hY hB hB).2.choose_spec.choose_spec.choose
    h hB hS G.base F.base ha J.base K.base hj hk U.chartComparison.baseMap V.chartComparison.baseMap
    U.chartComparison.baseComm V.chartComparison.baseComm q eq'
    (Ringed (presentationCechMap hX hB G)) (Ringed (presentationCechMap hY hB F))
    (P.totalSquares hX hY hB hB).1.choose_spec.choose _ _ U.transitivity V.transitivity
    (bigJFixed_site_boundary U) (bigJFixed_site_boundary V)
  have H' := H (relativeDmCotangentDescent_counit_isIso G hX hB)
    (relativeDmCotangentDescent_counit_isIso F hY hB)
    (bigJFixed_smooth_counit g h hX hB hS hs G J.base U.chartComparison.baseMap
      U.chartComparison.baseComm U.atlasLift)
    (bigJFixed_smooth_counit f h hY hB hS hs F K.base V.chartComparison.baseMap
      V.chartComparison.baseComm V.atlasLift)
  dsimp only [ε,ε',p,q,RelativeDmCotangentPresentation.cotangentObject,
    relativeCotangentDescentObject.ofRingedTopos, presentationCechMap, representedSmoothCech,
    cechSiteHasDerivedCategory] at H' ⊢
  set_option backward.isDefEq.respectTransparency true in
    with_reducible_and_instances exact H'

end HodgeAtoms.Stack
