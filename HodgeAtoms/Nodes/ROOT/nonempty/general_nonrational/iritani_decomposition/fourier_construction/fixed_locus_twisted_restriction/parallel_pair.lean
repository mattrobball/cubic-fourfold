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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.uncut_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_geometry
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



local notation "Str" a:arg => SimplicialSpaceEtaleSite.structureSheaf a
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- On the common refinement, both smooth transport maps preserve the two
unshifted cotangent triangles, with identical base chart data. -/
theorem bigJFixed_parallel_pair {X B : StackInGroupoids.{0}} {S : Scheme.{0}}
    {g : StackInGroupoids.Hom X B}
    (h : StackInGroupoids.Hom B (schemeStack S))
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hS : IsAlgebraicStack (schemeStack S))
    (hs : IsSmoothOver ⟨B,h⟩) (τ : StackInGroupoids.Hom X X)
    {G : RelativeDmCotangentPresentation g}
    {J : RelativeDmCotangentPresentation (g.vcomp h)}
    (U : StackCotangentTransitivityForComposite g h hX hB hS G J)
    (hj : J.base = schemeStackSmoothAtlas S)
    (c : (τ ≫ g : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ g ≫ 𝟙 B.toSchPseudofunctor)
    (w₀ : (𝟙 St[X] ≫ (g.vcomp h) : St[X] ⟶ St[schemeStack S]) ≅ (g.vcomp h) ≫ 𝟙 St[schemeStack S])
    (w₁ : (τ ≫ (g.vcomp h) : St[X] ⟶ St[schemeStack S]) ≅ (g.vcomp h) ≫ 𝟙 St[schemeStack S]) :
    ∃ (F : RelativeDmCotangentPresentation g) (K : RelativeDmCotangentPresentation (g.vcomp h))
      (V : StackCotangentTransitivityForComposite g h hX hB hS F K)
      (hk : K.base = schemeStackSmoothAtlas S)
      (P₀ : RelativeDmCotangentPresentationMap G F (𝟙 _) (𝟙 _)
        ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g) ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm))
      (P₁ : RelativeDmCotangentPresentationMap G F τ (𝟙 _) c)
      (ha : F.base = G.base),
    let I := 𝟙 St[B]
    let L := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS J.base G.base
      U.chartComparison.baseMap U.chartComparison.baseComm)
    let M := DerivedCategory.Q.obj (smoothRelativeCotangentOnCech h hB hS K.base F.base
      V.chartComparison.baseMap V.chartComparison.baseComm)
    (⟨P₀.baseMap,P₀.baseComm⟩ : Σ k : F.base.U ⟶ G.base.U,
      ofPresheafHom (yoneda.map k) ≫ G.base.map ≅ F.base.map ≫ I) = ⟨P₁.baseMap,P₁.baseComm⟩ ∧
    ∃ (hx : HEq (smoothAtlasCechMap I hB hB G.base F.base P₀.baseMap P₀.baseComm)
        (𝟙 (representedSmoothCech B hB G.base)))
      (hy : HEq (smoothAtlasCechMap I hB hB G.base F.base P₁.baseMap P₁.baseComm)
        (𝟙 (representedSmoothCech B hB G.base))) (hm : HEq M L),
    let r := bigJFixed_smooth_arrow hX hX hB hB P₀ (congrArg (representedSmoothCech B hB) ha)
      hx L M hm (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    let s := bigJFixed_smooth_arrow hX hX hB hB P₁ (congrArg (representedSmoothCech B hB) ha)
      hy L M hm (bigJFixed_site_first U).choose (bigJFixed_site_first V).choose
    (let H := ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism (𝟙 St[X]) hX hX)
    let η := inducedEtaleRingedToposMorphism (𝟙 St[X]) hX hX
    letI := unboundedTotalDirectImageCommShift η
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
    IsIso r ∧
      H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ r⟦(1 : ℤ)⟧' =
        (RelativeDmCotangentDescent hX hX hB hB g g (𝟙 St[X]) (𝟙 _) ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) g) ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) g).symm) G F).val ≫ V.transitivity ∧
      r ≫ V.first = H.map U.first ≫
        (RelativeDmCotangentDescent hX hX hS hS (g.vcomp h) (g.vcomp h) (𝟙 St[X]) (𝟙 _) w₀ J K).val) ∧
    (let H := ringedToposTotalLeftPullback _ _ (inducedEtaleRingedToposMorphism τ hX hX)
    let η := inducedEtaleRingedToposMorphism τ hX hX
    letI := unboundedTotalDirectImageCommShift η
    letI : H.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ η).derivedAdj.leftAdjointCommShift ℤ
    IsIso s ∧
      H.map U.transitivity ≫ (H.commShiftIso 1).hom.app U.pullback ≫ s⟦(1 : ℤ)⟧' =
        (RelativeDmCotangentDescent hX hX hB hB g g τ (𝟙 _) c G F).val ≫ V.transitivity ∧
      s ≫ V.first = H.map U.first ≫
        (RelativeDmCotangentDescent hX hX hS hS (g.vcomp h) (g.vcomp h) τ (𝟙 _) w₁ J K).val) := by
  obtain ⟨F,K,V,hk,P₀,P₁,ha,hp₀,he₀,hp₁,he₁,A₀,A₁,hA₀,hA₁,hc₀,hc₁⟩ :=
    bigJFixed_parallel_geometry h hX hB hS τ U hj c w₀ w₁
  obtain ⟨hx,hm,H⟩ := bigJFixed_uncut_transport h hX hX hB hS hs (𝟙 St[X]) U V hj hk
    P₀ ha hp₀ he₀ A₀ hA₀ hc₀
  obtain ⟨hy,hm₁,H'⟩ := bigJFixed_uncut_transport h hX hX hB hS hs τ U V hj hk
    P₁ ha hp₁ he₁ A₁ hA₁ hc₁
  refine ⟨F,K,V,hk,P₀,P₁,ha,?_,hx,hy,hm,?_,?_⟩
  · exact Sigma.ext (hp₀.trans hp₁.symm) (he₀.trans he₁.symm)
  · exact H
  · exact H'

end HodgeAtoms.Stack
