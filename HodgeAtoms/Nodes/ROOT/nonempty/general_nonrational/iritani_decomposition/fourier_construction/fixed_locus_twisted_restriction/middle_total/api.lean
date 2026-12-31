module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_descent.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.composite_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_glue.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_refinement.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api.relative_dm_cotangent_identity_descent_isIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_map.api
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.etale_to_stack_module.ringed_iso_formal
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_refine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDm_comp_algebraic.raw_equalities
public section
namespace HodgeAtoms
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X
open DerivedCategory
set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The pulled Cartesian comparison on the total site followed by the
first map of the Čech tower agrees with the descended cotangent map. -/
theorem bigJFixed_middle_total
    {W X A C D : StackInGroupoids.{0}}
    (hW : IsDeligneMumford W) (hX : IsDeligneMumford X)
    (hA : IsAlgebraicStack A) (hC : IsAlgebraicStack C) (hD : IsAlgebraicStack D)
    {p : St X ⟶ St A} {u : St D ⟶ St A} {c : St C ⟶ St X} {h : St C ⟶ St D}
    {η : c ≫ p ≅ h ≫ u}
    (hc : IsTwoCartesianWithCell p u c h η) (g : St W ⟶ St C)
    (P : RelativeDmCotangentPresentation p)
    (G : RelativeDmCotangentPresentation g) (L : RelativeDmCotangentPresentation (g ≫ h))
    (T : StackCotangentTransitivityForComposite g h hW hC hD G L)
    (hv : _)
    (H : RelativeDmCotangentPresentationMap P
      (RelativeDmCotangentPresentation.mk (f := h) L.base G.base
        T.chartComparison.baseMap T.chartComparison.baseComm hv) c u η) :
    let e := (α_ g c p) ≪≫ Bicategory.whiskerLeftIso g η ≪≫ (α_ g h u).symm
    let α := (RelativeDmCotangentDescent hX hW hA hD p (g ≫ h) (g ≫ c) u e P L).val
    let Q := T.chartComparison
    let M := dmCotangentToCechComposite hW hC hD G L Q
    let t := smoothAtlasCechMap h hC hD L.base G.base Q.baseMap Q.baseComm
    IsIso M → ∃ i : _ ⟶ (cechDerivedPullbackToDm hW hC G).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{1} (Ringed t).structureMap)),
      i ≫ descendFromCechPullback hW hC G (cechCompositeCotangentMap t
        (presentationCechMap hW hC G)) = α ≫ M ∧
      IsIso ((homologyFunctor _ 0).map i) ∧ Epi ((homologyFunctor _ (-1)).map i) := by
  intro e α Q M t hM
  have sq := bigJFixed_tower_square G L Q hv
  obtain ⟨bc,be,⟨ik,ib,ix,iu,ic,ih⟩,⟨jk,jb,jx,ju,jc,jh⟩,hik,hix,hjk,hjx,hib,hjb,hu⟩ := sq
  dsimp only at hik hjk hib hjb
  subst ik jk ib jb
  cases eq_of_heq hix
  cases eq_of_heq hjx
  cases eq_of_heq hu
  let A := RelativeDmCotangentPresentation.mk (f := h) L.base G.base Q.baseMap Q.baseComm hv
  let B := RelativeDmCotangentPresentation.mk (f := g ≫ h) L.base G.source
    (G.chartMap ≫ Q.baseMap) bc be
  let idc := (λ_ (g ≫ h)) ≪≫ (ρ_ (g ≫ h)).symm
  let I : RelativeDmCotangentPresentationMap A B g (𝟙 _)
      (Iso.refl (g ≫ h) ≪≫ (ρ_ (g ≫ h)).symm) :=
    ⟨G.chartMap,𝟙 _,G.chartComm,iu,ic,ih⟩
  let J : RelativeDmCotangentPresentationMap L B (𝟙 _) (𝟙 _) idc :=
    ⟨Q.sourceMap,𝟙 _,Q.sourceComm,iu,jc,jh⟩
  have factor := bigJFixed_middle_refine hW hX hA hC hD hc g H I J
  dsimp only at factor
  have pair := bigJFixed_total_refinement hW hC hD G L.base Q.baseMap Q.baseComm hv bc be iu ic ih
  dsimp only at pair
  erw [pair] at factor
  dsimp only at factor
  obtain ⟨a,ha,h₀,h₁⟩ := factor
  have cc := bigJFixed_total_glue hW hC hD G L Q α hv bc be iu ic ih jc jh a hM
  exact ⟨a,cc ha,h₀,h₁⟩

end HodgeAtoms
