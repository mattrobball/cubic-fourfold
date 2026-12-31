module

public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_projection_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_segre.degree_transport
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compare deformations over the same test stack. Any Cartesian comparison of
the bundles respecting the resulting cone map transports the virtual pullback. -/
theorem exists_coneComparison_virtualPullback {K : Type u} [Field K]
    {W W' Z : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w' : StackOver.Hom W' Z}
    {hW : IsSeparatedDMFiniteType W} {hW' : IsSeparatedDMFiniteType W'}
    (hZ : IsSeparatedDMFiniteType Z) {r : ℕ}
    {E : StackFiniteLocallyFreeModule W.X} {E' : StackFiniteLocallyFreeModule W'.X}
    (G : NormalConeEmbeddingInBundle w hW r E)
    (G' : NormalConeEmbeddingInBundle w' hW' r E')
    (e : StackOver.Hom W W') (he : e.left.IsFiberwiseEquiv)
    (sq : IsTwoCartesian e.left w.left w'.left (𝟙 Z.toOver : StackOver.Hom Z Z).left) :
    ∃ (m : StackOver.Hom G.deformation.total G'.deformation.total)
      (c : StackOver.Hom (G.deformation.zero.toStackOver G.deformation.total)
        (G'.deformation.zero.toStackOver G'.deformation.total)),
      m.left.vcomp G'.deformation.parameter = G.deformation.parameter ∧
      IsTwoCartesian m.left G.deformation.projection.left G'.deformation.projection.left
        (𝟙 Z.toOver : StackOver.Hom Z Z).left ∧
      IsTwoCartesian c.left (G.deformation.zero.inclusionOver G.deformation.total).left
        (G'.deformation.zero.inclusionOver G'.deformation.total).left m.left ∧
      IsTwoCartesian c.left G.deformation.zeroProjection.left G'.deformation.zeroProjection.left
        e.left ∧
      ∀ (b : StackOver.Hom (bundleTotalSpace hW.1 G.bundle) (bundleTotalSpace hW'.1 G'.bundle)),
        IsTwoCartesian b.left (bundleProj hW.1 G.bundle).left
          (bundleProj hW'.1 G'.bundle).left e.left →
        IsTwoCartesian c.left G.embed.left G'.embed.left b.left →
        ∀ (hp : IsProperMorphismDMStacks hW hW' e) (k : ℤ) (x : rationalChowGroup Z.X k),
          chowProperPushforward K (k - (r : ℤ)) hW hW' e hp
            (normalConeBundleVirtualPullback G hZ k x) =
          normalConeBundleVirtualPullback G' hZ k x := by
  let p : StackOver.Hom Z Z := 𝟙 Z.toOver
  obtain ⟨hf, hd, hid⟩ := rationalChowFlatPullback_id Z hZ
  obtain ⟨m, hpar, hm, hmf, hmd⟩ := exists_deformation_baseChange_flat p e sq
    G'.deformation G.deformation hZ hZ G'.deformationFinite G.deformationFinite hf hd
  obtain ⟨c, hc⟩ := exists_zero_fibre_map G'.deformation G.deformation m hpar
  have hz := G'.deformation.isTwoCartesian_zeroProjection G.deformation
    (p := p) (q := e) (m := m) (c := c) sq hm hc
  refine ⟨m, c, hpar, hm, hc, hz, ?_⟩
  intro b hb hbc hp k x
  obtain ⟨_, hef, hed⟩ := equiv_isProper_flat_pureDimensionZero hW hW' e he
  obtain ⟨hcf, hcd⟩ := isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hmf hmd
  have hs := stackDeformationSpecialization_flatPullback_of_isTwoCartesian p G'.deformation
    G.deformation hZ hZ G'.deformationFinite G.deformationFinite G'.parameterFlat
    G.parameterFlat G'.openFlat G'.openDim G.openFlat G.openDim hf 0 hd G'.coneFinite
    G.coneFinite m hpar hm hmf hmd c hc hcf hcd
  have h := normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
    (hZ := hZ) (hZ₁ := hZ) r G' G p hf 0 hd e hef hed sq c hcf hcd hs b hb hbc k
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply] at hx
  have trans : ∀ {a a' : ℤ} (eq : a = a') (y : rationalChowGroup Z.X a),
      rationalChowReindex (congrArg (fun j : ℤ => j - (r : ℤ)) eq)
        (normalConeBundleVirtualPullback G hZ a y) =
      normalConeBundleVirtualPullback G hZ a' (rationalChowReindex eq y) := by
    intro a a' eq y
    cases eq
    rw [rationalChowReindex_rfl, rationalChowReindex_rfl]
  have ht := trans (a := k + ((0 : ℕ) : ℤ)) (Int.add_zero k) (rationalChowFlatPullback hZ hZ p hf 0 hd k x)
  rw [hid k x, hx, rationalChowReindex_trans] at ht
  rw [← ht]
  exact chowProperPushforward_flatPullback_of_equiv hW hW' e he hp hef hed _ _

end HodgeAtoms.Stack
