module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.realized_cones_match
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bundle_total_map_of_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.dual_modules_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.realization_assembly
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.childA_dualModules
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Let `i : B' ⟶ B` be representable flat and let the map from `X'` to the 2-fibre product of `X`
and `B'` over `B` be representable étale. Let `F` be an obstruction theory on `X'` compatible with
`E`, whose resolution is the termwise pullback of the resolution of `E`. Then `E` and `F` have
marked cone witnesses such that the presenting bundle of the second is the 2-Cartesian pullback of
the presenting bundle of the first and its marked cone is the inverse image of the first marked
cone. -/
theorem bfConeWitnesses_matching
    {K : Type} [Field K]
    {X X' B B' : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (hB : SmoothAlgebraicStackOfDimension B b) (hB' : SmoothAlgebraicStackOfDimension B' b')
    (p : StackOver.Hom X B) (p' : StackOver.Hom X' B')
    (g : StackOver.Hom X' X) (i : StackOver.Hom B' B)
    (e : (g.left ≫ p.left : X'.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ p'.left ≫ i.left)
    (lift : IsRepresentableWith (HoldsViaSome @Etale)
      (TauCeti.Stack.twoFiberProduct.lift.{1, 0} p.left i.left g.left p'.left e))
    (baseFlat : IsRepresentableWith (HoldsViaSome @Flat) i.left)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (geometry : E.ConeHypotheses hX hB p r₁ r₀)
    (F : RelativePerfectObstructionTheory p'.left hX'.1 hB'.1)
    (compatible : E.IsBaseChangeCompatible F g.left i.left e)
    (ranks : F.HasRanks r₁ r₀)
    (termwise :
      let P := Sheaf.modulePullback (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing X'.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)
      letI : P.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _
        (inducedEtaleRingedToposMorphism g.left hX.1 hX'.1)).choose
      Nonempty ((P.mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ≅
        F.resolution)) :
    ∃ (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
      (hF : BehrendFantechiConeWitness (E := F) hX' hB' p' r₁ r₀)
      (k : StackOver.Hom hF.presentation.bundle hE.presentation.bundle),
      IsTwoCartesian k.left hF.presentation.projection.left hE.presentation.projection.left
        g.left ∧
      hF.presentation.cone.subcone.inverseImage hF.presentation.quotient.left =
        (hE.presentation.cone.subcone.inverseImage
          hE.presentation.quotient.left).inverseImage k.left := by
  -- present the dual of the resolution of `E` by modules, bundles and a quotient stack
  obtain ⟨M₁, M₀, δ, d₀, d₁, hd, hM₁, hM₀⟩ :=
    dualModulesOfEtaleRanks X hX.1 (E.resolution.d (-1) 0) geometry.ranks.1 geometry.ranks.2
  obtain ⟨V₁⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₁ M₁ hM₁
  obtain ⟨V₀⟩ := bundleGeometry_totalSpaceExists X.X hX.1 r₀ M₀ hM₀
  obtain ⟨Q, hQ⟩ := behrendFantechiQuotientPart_exists_over X hX.1 M₀ M₁ δ V₁
  -- the pulled-back data
  have geometry' : F.ConeHypotheses hX' hB' p' r₁ r₀ :=
    F.coneHypotheses_of_hasRanks hX' hB' p' ranks
  obtain ⟨d₀', d₁', hd'⟩ :=
    exists_dualModules_pullback hX.1 hX'.1 g.left E.resolution F.resolution
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero termwise M₁ M₀ δ d₀ d₁ hd
  obtain ⟨V₁'⟩ := bundleGeometry_totalSpaceExists X'.X hX'.1 r₁
    (stackFiniteLocallyFree_pullback g.left M₁)
    (stackFiniteLocallyFree_pullback_rank g.left M₁ r₁ hM₁)
  obtain ⟨V₀'⟩ := bundleGeometry_totalSpaceExists X'.X hX'.1 r₀
    (stackFiniteLocallyFree_pullback g.left M₀)
    (stackFiniteLocallyFree_pullback_rank g.left M₀ r₀ hM₀)
  obtain ⟨Q', hQ'⟩ := behrendFantechiQuotientPart_exists_over X' hX'.1
    (stackFiniteLocallyFree_pullback g.left M₀) (stackFiniteLocallyFree_pullback g.left M₁)
    (stackFiniteLocallyFree_pullbackMap g.left δ) V₁'
  obtain ⟨gV, hover, hcart, huniv⟩ := exists_bundleTotalMap_of_pullback hX.1 hX'.1 g.left M₁ V₁ V₁'
  -- the matching realized cones
  obtain ⟨cone, cone', hp, hp', hreal, hreal', hcone⟩ :=
    bfRealizedCones_flatBaseChange hX hX' hB hB' p p' g i e lift baseFlat
      E geometry F geometry' compatible M₁ M₀ δ d₀ d₁ hd V₁ Q hQ V₁' Q' hQ' gV hover hcart huniv
  -- they give the two witnesses
  obtain ⟨G, hb, hπ, hC⟩ := openRestriction_coneWitness_of_realizedCone hX hB p E geometry
    M₁ M₀ δ d₀ d₁ hd V₁ V₀ Q hQ cone hp hreal
  obtain ⟨G', hb', hπ', hC'⟩ := openRestriction_coneWitness_of_realizedCone hX' hB' p' F geometry'
    (stackFiniteLocallyFree_pullback g.left M₁) (stackFiniteLocallyFree_pullback g.left M₀)
    (stackFiniteLocallyFree_pullbackMap g.left δ) d₀' d₁' hd' V₁' V₀' Q' hQ' cone' hp' hreal'
  let k : StackOver.Hom
      (⟨V₁'.total, V₁'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
      (⟨V₁.total, V₁.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) :=
    Over.homMk gV (by
      change gV.vcomp (V₁.proj.vcomp X.toBase) = V₁'.proj.vcomp X'.toBase
      refine (strongTrans_vcomp_assoc gV V₁.proj X.toBase).symm.trans ?_
      refine (congrArg (·.vcomp X.toBase) hover).trans ?_
      exact (strongTrans_vcomp_assoc V₁'.proj g.left X.toBase).trans
        (congrArg (V₁'.proj.vcomp ·) (Over.w g)))
  obtain ⟨k₂, hk₂, hk₂C⟩ := exists_matching_map_of_heq g
    (Over.homMk V₁.proj rfl : StackOver.Hom
      (⟨V₁.total, V₁.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X)
    G.presentation.projection
    (Over.homMk V₁'.proj rfl : StackOver.Hom
      (⟨V₁'.total, V₁'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X')
    G'.presentation.projection
    (cone.subcone.inverseImage (Q.bundleEq ▸ Q.quotient).left)
    (G.presentation.cone.subcone.inverseImage G.presentation.quotient.left)
    (cone'.subcone.inverseImage (Q'.bundleEq ▸ Q'.quotient).left)
    (G'.presentation.cone.subcone.inverseImage G'.presentation.quotient.left)
    (Q.bundleEq.symm.trans hb.symm) (Q'.bundleEq.symm.trans hb'.symm)
    ((heq_of_eqRec_hom_eq Q.bundleEq _ _ Q.projectionEq).symm.trans hπ.symm)
    ((heq_of_eqRec_hom_eq Q'.bundleEq _ _ Q'.projectionEq).symm.trans hπ'.symm)
    ((heq_inverseImage_eqRec Q.bundleEq Q.quotient cone.subcone).trans hC.symm)
    ((heq_inverseImage_eqRec Q'.bundleEq Q'.quotient cone'.subcone).trans hC'.symm)
    k hcart hcone
  exact ⟨G, G', k₂, hk₂, hk₂C⟩

end HodgeAtoms.Stack
