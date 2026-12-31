module
public import HodgeAtoms.Nodes.def.stack_layer.smooth_over

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cech_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.smooth_cotangent_local_model
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.augmentation_pullback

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

/-- The uncut domain term on the matching stack is the pullback of
the domain term on stable maps when the comparison keeps the prestable
atlas and both ground presentations use the identity atlas. -/
theorem bigJFixed_uncut_pullback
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
      Nonempty ((dmStackDerivedPullback τ hX hY).obj (U.pullback⟦(1 : ℤ)⟧) ≅ V.pullback⟦(1 : ℤ)⟧) := by
  intro a u₀ ep he
  obtain ⟨⟨w,_⟩,⟨_,_,cmp,_⟩⟩ := P.totalSquares hX hY hB hB
  have eq := (relativeCechSquareSourceMap_identityAtlas hB (stackIdentity_isRepresentable B)
    G.base F.base ha P.baseMap hp P.baseComm he).1
  have eq' := eq_of_heq (eq.trans (eqToHom_heq_id_cod _ _
    (congrArg (representedSmoothCech B hB) ha)).symm)
  rw [eq'] at w
  let p := smoothAtlasCechMap τ hY.isAlgebraicStack hX.isAlgebraicStack G.source F.source
    P.sourceMap P.sourceComm
  rw [U.pullback_eq,V.pullback_eq]
  have hU := perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne g h hX hB hS hs
    G J.base U.chartComparison.baseMap U.chartComparison.baseComm U.atlasLift
  have hV := perfectAmplitudeComplex_smoothRelativeCotangentPullback_shiftOne f h hY hB hS hs
    F K.base V.chartComparison.baseMap V.chartComparison.baseComm V.atlasLift
  obtain ⟨i⟩ := smoothRelativeCotangentPullbackToDm_augmentation_pullback_iso g h hX hB hS hs
    G J.base U.chartComparison.baseMap U.chartComparison.baseComm U.atlasLift
  obtain ⟨j⟩ := smoothRelativeCotangentPullbackToDm_augmentation_pullback_iso f h hY hB hS hs
    F K.base V.chartComparison.baseMap V.chartComparison.baseComm V.atlasLift
  obtain ⟨t⟩ := bigJFixed_uncut_chart h hB hS G.base F.base ha J.base K.base hj hk
    U.chartComparison.baseMap V.chartComparison.baseMap U.chartComparison.baseComm
    V.chartComparison.baseComm p (presentationCechMap hX hB G) (presentationCechMap hY hB F) w
  exact bigJFixed_uncut_descent hX hY hB τ G F p _ _ hU hV cmp
    ((ringedToposTotalLeftPullback _ _ (Ringed p)).mapIso i ≪≫ t ≪≫ j.symm)

end HodgeAtoms.Stack
