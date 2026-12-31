module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_proper_public.proper_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.dm_stack_proper_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

/-!
# Virtual pullback along a normal cone embedding commutes with proper push-forward
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The zero-section pullback of vector bundles commutes with push-forward along the base change `u`
of a proper map `q`. -/
theorem rationalChowZeroSectionGysin_properPushforward {K : Type u} [Field K]
    {W W₁ : StackOver (Spec (CommRingCat.of K))}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁} (r : ℕ)
    {E : StackFiniteLocallyFreeModule W.X} {E₁ : StackFiniteLocallyFreeModule W₁.X}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r E)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection W₁.X hW₁.1 r E₁)
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 V))
    (hf : IsFlatMorphismDMStacks (bundleProj hW.1 V).left)
    (hr : IsPureRelativeDimensionDMStacks (bundleProj hW.1 V).left r)
    (hV₁ : IsSeparatedDMFiniteType (bundleTotalSpace hW₁.1 V₁))
    (hf₁ : IsFlatMorphismDMStacks (bundleProj hW₁.1 V₁).left)
    (hr₁ : IsPureRelativeDimensionDMStacks (bundleProj hW₁.1 V₁).left r)
    (q : StackOver.Hom W₁ W) (hq : IsProperMorphismDMStacks hW₁ hW q)
    (u : StackOver.Hom (bundleTotalSpace hW₁.1 V₁) (bundleTotalSpace hW.1 V))
    (hu : IsProperMorphismDMStacks hV₁ hV u)
    (hsq : IsTwoCartesian u.left (bundleProj hW₁.1 V₁).left (bundleProj hW.1 V).left q.left)
    (d : ℤ) (z : rationalChowGroup (bundleTotalSpace hW₁.1 V₁).X (d + (r : ℤ))) :
    rationalChowZeroSectionGysin W hW r E V hV hf hr d
        (chowProperPushforward K (d + (r : ℤ)) hV₁ hV u hu z) =
      chowProperPushforward K d hW₁ hW q hq
        (rationalChowZeroSectionGysin W₁ hW₁ r E₁ V₁ hV₁ hf₁ hr₁ d z) := by
  have h₁ := LinearMap.congr_fun (chowProperPushforward_flatPullback_of_isTwoCartesian hW₁ hW hV hV₁ q hq
    (bundleProj hW.1 V) hf r hr (bundleProj hW₁.1 V₁) hf₁ hr₁ u hu (isTwoCartesian_swap hsq) d)
    (rationalChowZeroSectionGysin W₁ hW₁ r E₁ V₁ hV₁ hf₁ hr₁ d z)
  have h₂ := rationalChowFlatPullback_rationalChowZeroSectionGysin W₁ hW₁ r E₁ V₁ hV₁ hf₁ hr₁ d z
  have h₃ := h₁.trans (congrArg (chowProperPushforward K (d + (r : ℤ)) hV₁ hV u hu) h₂)
  exact (congrArg (rationalChowZeroSectionGysin W hW r E V hV hf hr d) h₃).symm.trans
    (rationalChowZeroSectionGysin_rationalChowFlatPullback W hW r E V hV hf hr d _)

/-- **Virtual pullback commutes with proper push-forward**, given a map of the deformation spaces for
which specialization commutes with push-forward and a Cartesian map `u` of the bundles that commutes
with the embeddings of the cones. -/
theorem normalConeBundleVirtualPullback_properPushforward {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁}
    {hZ : IsSeparatedDMFiniteType Z} {hZ₁ : IsSeparatedDMFiniteType Z₁}
    (r : ℕ) {E : StackFiniteLocallyFreeModule W.X} {E₁ : StackFiniteLocallyFreeModule W₁.X}
    (G : NormalConeEmbeddingInBundle w hW r E)
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ r E₁)
    (p : StackOver.Hom Z₁ Z) (hp : IsProperMorphismDMStacks hZ₁ hZ p)
    (q : StackOver.Hom W₁ W) (hq : IsProperMorphismDMStacks hW₁ hW q)
    (c : StackOver.Hom (G₁.deformation.zero.toStackOver G₁.deformation.total)
      (G.deformation.zero.toStackOver G.deformation.total))
    (hc : IsProperMorphismDMStacks G₁.coneFinite G.coneFinite c)
    (hspec : ∀ (k : ℤ) (x : rationalChowGroup Z₁.X k),
      stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
          G.openFlat G.openDim k (chowProperPushforward K k hZ₁ hZ p hp x) =
        chowProperPushforward K k G₁.coneFinite G.coneFinite c hc
          (stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite
            G₁.parameterFlat G₁.openFlat G₁.openDim k x))
    (u : StackOver.Hom (bundleTotalSpace hW₁.1 G₁.bundle) (bundleTotalSpace hW.1 G.bundle))
    (hu : IsTwoCartesian u.left (bundleProj hW₁.1 G₁.bundle).left
      (bundleProj hW.1 G.bundle).left q.left)
    (hue : Nonempty (@Iso ((G₁.deformation.zero.toStackOver
          G₁.deformation.total).X.toSchPseudofunctor ⟶
        (bundleTotalSpace hW.1 G.bundle).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (c.left.vcomp G.embed.left)
      (G₁.embed.left.vcomp u.left))) (a : ℤ) :
    (normalConeBundleVirtualPullback G hZ a).comp (chowProperPushforward K a hZ₁ hZ p hp) =
      (chowProperPushforward K (a - (r : ℤ)) hW₁ hW q hq).comp
        (normalConeBundleVirtualPullback G₁ hZ₁ a) := by
  apply LinearMap.ext
  intro x
  have huprop : IsProperMorphismDMStacks G₁.bundleFinite G.bundleFinite u :=
    isProperMorphismDMStacks_of_isTwoCartesian hW₁ hW G₁.bundleFinite G.bundleFinite hq
      (isTwoCartesian_swap hu)
  let S₁ := stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite
    G₁.parameterFlat G₁.openFlat G₁.openDim a x
  have hcomp := dmStackProperComposition G₁.coneFinite G₁.bundleFinite G.bundleFinite G₁.embed u
    G₁.embedProper huprop
  have hpush : chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
        (chowProperPushforward K a G₁.coneFinite G.coneFinite c hc S₁) =
      chowProperPushforward K a G₁.bundleFinite G.bundleFinite u huprop
        (chowProperPushforward K a G₁.coneFinite G₁.bundleFinite G₁.embed G₁.embedProper S₁) :=
    (LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso G₁.coneFinite G.coneFinite
      G.bundleFinite c G.embed _ hc G.embedProper hcomp hue a) S₁).symm.trans
      (LinearMap.congr_fun (chowProperPushforward_comp_eq_of_iso G₁.coneFinite G₁.bundleFinite
        G.bundleFinite G₁.embed u _ G₁.embedProper huprop hcomp ⟨Iso.refl _⟩ a) S₁)
  have hz : rationalChowReindex (X := (bundleTotalSpace hW.1 G.bundle).X)
        (Int.sub_add_cancel a (r : ℤ)).symm
        (chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper
          (stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
            G.openFlat G.openDim a (chowProperPushforward K a hZ₁ hZ p hp x))) =
      chowProperPushforward K (a - (r : ℤ) + (r : ℤ)) G₁.bundleFinite G.bundleFinite u huprop
        (rationalChowReindex (X := (bundleTotalSpace hW₁.1 G₁.bundle).X)
          (Int.sub_add_cancel a (r : ℤ)).symm
          (chowProperPushforward K a G₁.coneFinite G₁.bundleFinite G₁.embed G₁.embedProper S₁)) := by
    rw [hspec a x, hpush]
    exact (chowProperPushforward_reindex G₁.bundleFinite G.bundleFinite u huprop
      (Int.sub_add_cancel a (r : ℤ)).symm _).symm
  exact (congrArg (rationalChowZeroSectionGysin W hW r E G.bundle G.bundleFinite G.bundleFlat
    G.bundleDim (a - (r : ℤ))) hz).trans
    (rationalChowZeroSectionGysin_properPushforward r G.bundle G₁.bundle G.bundleFinite G.bundleFlat
      G.bundleDim G₁.bundleFinite G₁.bundleFlat G₁.bundleDim q hq u huprop hu (a - (r : ℤ)) _)

end HodgeAtoms.Stack
