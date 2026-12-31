module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
import HodgeAtoms.Nodes.«def».chow.deformation_specialization.api
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.virtual_pullback_push
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.embedding_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.section_family
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.off_diagonal.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- **The virtual pullback does not depend on the conormal surjection.** Two embeddings of the normal cone
of `w : W ⟶ M` in isomorphic bundles, each induced by a surjection from the dual of the bundle to
the conormal sheaf, give the same pullback. The surjections need not correspond. -/
theorem normalConeBundleVirtualPullback_eq_of_isInducedBy
    {k : Type} [Field k] {W M : StackOver (Spec (CommRingCat.of k))}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (w : StackOver.Hom W M) {c : ℕ}
    -- the first surjection and embedding
    {F X : StackInGroupoids.{0}} {f : StackInGroupoids.Hom F X}
    {N : StackFiniteLocallyFreeModule F} (ν : StackConormalSurjection f N)
    (pW : StackInGroupoids.Hom W.X F) (pM : StackInGroupoids.Hom M.X X)
    (cell : (show W.X.toSchPseudofunctor ⟶ F.toSchPseudofunctor from pW) ≫
        (show F.toSchPseudofunctor ⟶ X.toSchPseudofunctor from f) ≅
      (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≫
        (show M.X.toSchPseudofunctor ⟶ X.toSchPseudofunctor from pM))
    (cartesian : IsTwoCartesian pW w.left f pM)
    (smooth : IsRepresentableWith (HoldsViaSome @Smooth) pM)
    (closed : HodgeAtoms.Stack.IsClosedImmersion f)
    (G : NormalConeEmbeddingInBundle w hW c (stackFiniteLocallyFree_pullback pW N))
    (hG : G.IsInducedBy pM cell ν)
    -- the second surjection and embedding, for the immersion `w` itself
    (ν' : StackConormalSurjection w.left (stackFiniteLocallyFree_pullback pW N))
    (G' : NormalConeEmbeddingInBundle w hW c (stackFiniteLocallyFree_pullback
      (𝟙 W.X.toSchPseudofunctor) (stackFiniteLocallyFree_pullback pW N)))
    (hG' : G'.IsInducedBy (𝟙 M.X.toSchPseudofunctor)
      (λ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left) ≪≫
        (ρ_ (show W.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from w.left)).symm) ν')
    (a : ℤ) :
    normalConeBundleVirtualPullback G hM a = normalConeBundleVirtualPullback G' hM a := by
  obtain ⟨g, hge, hgf, hgd, hsp, u, hue, huc, χ₀, χ₁, σ₀, σ₁, h₀, h₁, charts⟩ :=
    exists_sections_of_embeddings hW hM w ν pW pM cell cartesian smooth G hG ν' G' hG'
  refine LinearMap.ext fun z => ?_
  let α := stackDeformationSpecialization G.deformation hM G.deformationFinite G.parameterFlat G.openFlat
    G.openDim a z
  let β := stackDeformationSpecialization G'.deformation hM G'.deformationFinite G'.parameterFlat
    G'.openFlat G'.openDim a z
  obtain ⟨pg, -, -⟩ := equiv_isProper_flat_pureDimensionZero G'.coneFinite G.coneFinite g hge
  obtain ⟨pu, -, -⟩ := equiv_isProper_flat_pureDimensionZero G'.bundleFinite G.bundleFinite u hue
  let e₀ : StackOver.Hom (G'.deformation.zero.toStackOver G'.deformation.total)
      (bundleTotalSpace hW.1 G.bundle) := CategoryStruct.comp (X := StackOver.toOver _)
    (Y := StackOver.toOver _) (Z := StackOver.toOver _) g G.embed
  let e₁ : StackOver.Hom (G'.deformation.zero.toStackOver G'.deformation.total)
      (bundleTotalSpace hW.1 G.bundle) := CategoryStruct.comp (X := StackOver.toOver _)
    (Y := StackOver.toOver _) (Z := StackOver.toOver _) G'.embed u
  have p₀ : IsProperMorphismDMStacks G'.coneFinite G.bundleFinite e₀ :=
    dmStackProperComposition G'.coneFinite G.coneFinite G.bundleFinite g G.embed pg G.embedProper
  have p₁ : IsProperMorphismDMStacks G'.coneFinite G.bundleFinite e₁ :=
    dmStackProperComposition G'.coneFinite G'.bundleFinite G.bundleFinite G'.embed u G'.embedProper pu
  -- the two maps from the zero fibre have the same pushforward
  have key : chowProperPushforward k a G'.coneFinite G.bundleFinite e₀ p₀ β =
      chowProperPushforward k a G'.coneFinite G.bundleFinite e₁ p₁ β :=
    chowProperPushforward_eq_of_sections (K := k) hW G'.coneFinite G.bundle G.bundleFinite
      G'.deformation.zeroProjection σ₀ σ₁ e₀ e₁ p₀ p₁ χ₀ χ₁ h₀ h₁ charts a β
  have hα : chowProperPushforward k a G'.coneFinite G.coneFinite g pg β = α :=
    (congrArg (chowProperPushforward k a G'.coneFinite G.coneFinite g pg) (hsp a z)).symm.trans
      (chowProperPushforward_flatPullback_of_equiv G'.coneFinite G.coneFinite g hge pg hgf hgd a α)
  have k₀ : chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper α =
      chowProperPushforward k a G'.bundleFinite G.bundleFinite u pu
        (chowProperPushforward k a G'.coneFinite G'.bundleFinite G'.embed G'.embedProper β) := by
    refine Eq.trans ?_ ((chowProperPushforward_of_comp_eq G'.coneFinite G.coneFinite G.bundleFinite a g
      G.embed e₀ rfl pg G.embedProper p₀ β).symm.trans (key.trans
        (chowProperPushforward_of_comp_eq G'.coneFinite G'.bundleFinite G.bundleFinite a G'.embed u e₁ rfl
          G'.embedProper pu p₁ β)))
    exact congrArg (chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper) hα.symm
  refine (normalConeBundleVirtualPullback_eq_of_embed_spec G hM a z _ ((congrArg (fun l =>
    chowProperPushforward k a G.coneFinite G.bundleFinite G.embed G.embedProper (l z))
      (stackDeformationSpecialization_eq_choose G.deformation hM G.deformationFinite G.parameterFlat
        G.openFlat G.openDim a).symm).trans k₀)).trans ?_
  refine Eq.trans ?_ (normalConeBundleVirtualPullback_eq_of_embed_spec G' hM a z _ (congrArg (fun l =>
    chowProperPushforward k a G'.coneFinite G'.bundleFinite G'.embed G'.embedProper (l z))
      (stackDeformationSpecialization_eq_choose G'.deformation hM G'.deformationFinite G'.parameterFlat
        G'.openFlat G'.openDim a).symm)).symm
  -- the zero section pullbacks of the two bundles agree
  refine (congrArg (rationalChowZeroSectionGysin W hW c _ G.bundle G.bundleFinite G.bundleFlat G.bundleDim
    (a - (c : ℤ))) (chowProperPushforward_reindex G'.bundleFinite G.bundleFinite u pu
      (Int.sub_add_cancel a (c : ℤ)).symm _).symm).trans ?_
  refine (rationalChowZeroSectionGysin_properPushforward c G.bundle G'.bundle G.bundleFinite G.bundleFlat
    G.bundleDim G'.bundleFinite G'.bundleFlat G'.bundleDim (𝟙 (StackOver.toOver W))
    (dmStackProperIdentity W hW) u pu huc (a - (c : ℤ)) _).trans ?_
  exact LinearMap.congr_fun (chowProperPushforward_id k (a - (c : ℤ)) hW).2 _

end HodgeAtoms
