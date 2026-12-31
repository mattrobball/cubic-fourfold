module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_canonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_total_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_cech.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_counit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_descent_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.api.ringedToposCotangentDescendedMap_apply
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.first_descent.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_atlas_projection

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open CategoryTheory.Sheaf
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "SchemeMap" k:arg => HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)
local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)
set_option quotPrecheck false in
local notation "Cmp" d:arg p:arg =>
  @CategoryTheory.Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
    (SimplicialSpaceEtaleSite.pullbackFunctorCompIso d p) (Type 1) _
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.topology _)
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism d).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ d)).1

/-- **Atlases of a product.** Let `B = D × Y` with `Y` a smooth scheme over a field, and let `p : X ⟶ B`
have the component `t : X ⟶ Y`. There are presentations `G` of `p`, `F` of `X ⟶ D` and `A` of `Y`, the first two
related by a transitivity triangle, for which the atlas of `B` is the product of the atlases of `D` and `Y`
and the maps of the source charts agree. -/
theorem exists_productTransitivity {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    (d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))) (π : StackInGroupoids.Hom B D)
    (v : StackInGroupoids.Hom B (schemeStack Y)) (hsq : IsTwoCartesian v π (schemeStackMap y) d)
    (p : StackInGroupoids.Hom X B)
    (t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) (et : p ≫ v ≅ t)
    (dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d) :
    ∃ (A : RelativeDmCotangentPresentation (schemeStackMap y))
      (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
      (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
      (I : RelativeDmCotangentPresentationMap A F t d dt) (m : G.base.U ⟶ A.source.U),
      IsPullback m T.chartComparison.baseMap A.chartMap I.baseMap ∧
      Nonempty (SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v) ∧
      T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m ∧
      A.base = schemeStackSmoothAtlas (Spec (CommRingCat.of K)) ∧ A.source = schemeStackSmoothAtlas Y := by
  obtain ⟨a⟩ := hD.nonempty_smoothAtlas
  obtain ⟨b,k,m,s,ek,em,es,hp,hl,r,eB,eD,he,hr⟩ :=
    exists_productAtlas hB hD y d π v hsq a
  obtain ⟨G,F,T,hb,ha,hk,hi⟩ :=
    productAtlasTriangle hX hB hD p π a b k ek r eB eD he hr hl
  subst b a
  obtain rfl : T.chartComparison.baseMap = k := eq_of_heq hk
  obtain ⟨A,I,m',h⟩ := productAtlasProjection hX hB hD y d π v p t et dt G F T hi m s em es hp
  exact ⟨A,G,F,T,I,m',h⟩

/-- The derived pullback of a cotangent complex to a stack `X` can be computed on the Čech nerve of any
presentation with source `X`. -/
theorem exists_pullbackIso_of_presentation {X C B S : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X C} {h : StackInGroupoids.Hom B S}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hB : IsDeligneMumford B) (hS : IsAlgebraicStack S)
    (g : StackInGroupoids.Hom X B) (P : RelativeDmCotangentPresentation f)
    (A : RelativeDmCotangentPresentation h) {W : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    (p : representedSmoothCech X hX.isAlgebraicStack P.source ⟶
      representedSmoothCech B hB.isAlgebraicStack A.source)
    (c₀ : W ⟶ representedSmoothCech S hS A.base)
    (F' : RingedToposMorphism (SimplicialSpaceEtaleSite.structureSheaf W)
      (SimplicialSpaceEtaleSite.structureSheaf (representedSmoothCech X hX.isAlgebraicStack P.source))) :
    let ε := relativeCotangentAugmentation hB.isAlgebraicStack (𝟙 B.toSchPseudofunctor)
      (stackIdentity_isRepresentable B) A.source hB
    let ε' := relativeCotangentAugmentation hX.isAlgebraicStack (𝟙 X.toSchPseudofunctor)
      (stackIdentity_isRepresentable X) P.source hX
    let η := inducedEtaleRingedToposMorphism g hB hX
    let F := Ringed (presentationCechMap hB hS A)
    ∀ (e : RingedToposMorphism.Iso (ε.comp (Ringed p)) (η.comp ε'))
      (δ : RingedToposMorphism.Iso (F.comp (Ringed p)) ((Ringed c₀).comp F')),
    ∃ i : (dmStackDerivedPullback g hB hX).obj (A.cotangentObject hB hS) ≅
        (unboundedTotalDirectImage ε').obj
          ((ringedToposTotalLeftPullback _ _ (Ringed p)).obj (ringedToposCotangentComplex.{1} F)),
      i.hom ≫ (unboundedTotalDirectImage ε').map
          (ringedToposCotangentBaseChange.{1} F F' (Ringed c₀) (Ringed p) δ) =
        ringedToposCotangentDescendedMap ε ε' η (Ringed p) (Ringed c₀) F F' e δ := by
  intro ε ε' η F e δ
  let L := A.cotangentObject hB hS
  let M := (dmStackDerivedPullback g hB hX).obj L
  have hle : M.IsLE 0 :=
    dmStackDerivedPullback_isLE_zero g hB hX L (relativeDmCotangent_isLE A hB hS)
  have hu := relativeDmCotangentUnitIso P hX hC M 0 hle
    (stacksTag08F4DerivedPullbackQcoh g hB hX L
      (relativeDmCotangent_cohomology_isQuasicoherent A hB hS))
    (derivedPullbackDirectImageAdjunction.{1} _ _ ε').derivedAdj
  exact ringedToposCotangentDescendedMap_sourceIso ε ε' η (Ringed p) (Ringed c₀)
    F F' e δ hu (relativeDmCotangentDescent_counit_isIso A hB hS)

/-- **The cotangent complex of a product on the Čech nerves.** For the atlases of
`exists_productTransitivity`, the pullback of the cotangent complex of `Y` to `X` is the pullback of the
cotangent complex of the map of Čech nerves of `B ⟶ D`, compatibly with the maps to that of `X ⟶ D`. -/
theorem exists_productCechIso {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    {y : Y ⟶ Spec (CommRingCat.of K)}
    {d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))} {π : StackInGroupoids.Hom B D}
    {v : StackInGroupoids.Hom B (schemeStack Y)} {p : StackInGroupoids.Hom X B}
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
    (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
    {t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor}
    {dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d}
    (I : RelativeDmCotangentPresentationMap A F t d dt)
    (m : G.base.U ⟶ A.source.U) (em : SchemeMap m ≫ A.source.map ≅ G.base.map ≫ v)
    (sq : IsTwoCartesian v π (schemeStackMap y) d)
    (cart : IsPullback m T.chartComparison.baseMap A.chartMap I.baseMap)
    (hs : T.chartComparison.sourceMap ≫ I.sourceMap = G.chartMap ≫ m)
    (hAb : A.base = schemeStackSmoothAtlas (Spec (CommRingCat.of K)))
    (hAs : A.source = schemeStackSmoothAtlas Y) :
    ∃ i : (dmStackDerivedPullback t (SDM Y) hX).obj (A.cotangentObject (SDM Y) hS) ≅
        (cechDerivedPullbackToDm hX hB G).obj (DerivedCategory.Q.obj
          (cotangentCochainComplexOfSheafMap.{1} (Ringed (smoothAtlasCechMap π hB hD F.base G.base
            T.chartComparison.baseMap T.chartComparison.baseComm)).structureMap)),
      i.hom ≫ descendFromCechPullback hX hB G
        (cechCompositeCotangentMap
          (smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm)
          (presentationCechMap hX hB G)) =
        (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π) t d dt A F).val ≫
          dmCotangentToCechComposite hX hB hD G F T.chartComparison := by
  let f := presentationCechMap (SDM Y) hS A
  let fπ := smoothAtlasCechMap π hB hD F.base G.base T.chartComparison.baseMap T.chartComparison.baseComm
  let c := smoothAtlasCechMap v hB (SDM Y).isAlgebraicStack A.source G.base m em
  let c₀ := smoothAtlasCechMap d hD hS A.base F.base I.baseMap I.baseComm
  let p₁ := presentationCechMap hX hB G
  have w : c ≫ f = fπ ≫ c₀ := productCech_square hX hB hD hS A G F T I m em cart.w
  obtain ⟨δ₀, hδ₀⟩ := SimplicialSpaceEtaleSite.ringedToposMorphism_square_iso f c c₀ fπ w
  have iso := productCech_baseChange_isIso hX hB hD hS A G F T I m em sq cart hAb hAs w δ₀ hδ₀
  obtain ⟨δ, e, κ, paste, htot⟩ := productCech_total hX hB hD hS A G F T I m em hs w δ₀ hδ₀
  obtain ⟨i, hi⟩ := exists_pullbackIso_of_presentation hX hB (SDM Y) hS t G A (p₁ ≫ c) c₀
    ((Ringed fπ).comp (Ringed p₁)) e δ
  obtain ⟨u, hu⟩ := exists_cechDerivedPullbackToDm_iso hX hB G fπ
  let β := @asIso _ _ _ _ (ringedToposCotangentBaseChange.{1} (Ringed f) (Ringed fπ) (Ringed c₀) (Ringed c) δ₀) iso
  let ρ := κ ≪≫ (ringedToposTotalLeftPullback _ _ (Ringed p₁)).mapIso β
  refine ⟨i ≪≫ (unboundedTotalDirectImage _).mapIso ρ ≪≫ u, ?_⟩
  refine Eq.trans ?_ (hi.trans htot)
  rw [paste]
  refine (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) ?_)
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hu).trans ?_)
  refine (Functor.map_comp _ _ _).symm.trans (congrArg _ ?_)
  exact Category.assoc _ _ _

/-- **The first map of the transitivity triangle of a product.** Let `B = D × Y` and `p : X ⟶ B`. In a
transitivity triangle for `X ⟶ B ⟶ D` the first map is the differential of the component `t : X ⟶ Y`. -/
theorem exists_productCotangentFirst {K : Type} [Field K] {X B D : StackInGroupoids.{0}}
    {Y : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    (d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))) (π : StackInGroupoids.Hom B D)
    (v : StackInGroupoids.Hom B (schemeStack Y)) (sq : IsTwoCartesian v π (schemeStackMap y) d)
    (p : StackInGroupoids.Hom X B)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K))))
    (t : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor) (et : p ≫ v ≅ t)
    (dt : t ≫ schemeStackMap y ≅ p.vcomp π ≫ d)
    (A : RelativeDmCotangentPresentation (schemeStackMap y)) :
    ∃ (G : RelativeDmCotangentPresentation p) (F : RelativeDmCotangentPresentation (p.vcomp π))
      (T : StackCotangentTransitivityForComposite p π hX hB hD G F)
      (j : (dmStackDerivedPullback t (SDM Y) hX).obj (A.cotangentObject (SDM Y) hS) ≅ T.pullback),
      j.hom ≫ T.first =
        (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π) t d dt A F).val := by
  obtain ⟨A', G, F, T, I, m, cart, ⟨em⟩, hs, hAb, hAs⟩ :=
    exists_productTransitivity hX hB hD y d π v sq p t et dt
  obtain ⟨i, hi⟩ := exists_productCechIso hX hB hD hS A' G F T I m em sq cart hs hAb hAs
  obtain ⟨j, hj, -⟩ := bigJFixed_first_descent hX hB hD G F T _
    (smoothPullbackToCotangentPullback_isIso hX hB hD G F T.chartComparison T.atlasLift)
    (dmCotangentToCechComposite_isIso hX hB hD G F T.chartComparison T.atlasLift) i hi
  refine ⟨G, F, T, (dmStackDerivedPullback t (SDM Y) hX).mapIso
    (dmCotangentIdentitySquareIso (SDM Y) hS (schemeStackMap y) A A') ≪≫ j, ?_⟩
  rw [Iso.trans_hom, Category.assoc, hj]
  exact dmStackDerivedPullback_map_identitySquareIso_comp (SDM Y) hX hS hD (schemeStackMap y) (p.vcomp π)
    t d dt A A' F

end HodgeAtoms.Stack
