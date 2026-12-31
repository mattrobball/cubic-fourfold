module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.flat_proper_base_change_square
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_section_gysin_flat_isTwoCartesian
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Virtual pullback along a normal cone embedding commutes with flat pullback along a map of
the ambient stacks, given a compatible flat base change of deformations, zero fibres, bundles
and cone embeddings. -/
theorem normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian {K : Type u} [Field K]
    {W Z W₁ Z₁ : StackOver (Spec (CommRingCat.of K))}
    {w : StackOver.Hom W Z} {w₁ : StackOver.Hom W₁ Z₁}
    {hW : IsSeparatedDMFiniteType W} {hW₁ : IsSeparatedDMFiniteType W₁}
    {hZ : IsSeparatedDMFiniteType Z} {hZ₁ : IsSeparatedDMFiniteType Z₁}
    (r : ℕ) {E : StackFiniteLocallyFreeModule W.X} {E₁ : StackFiniteLocallyFreeModule W₁.X}
    (G : NormalConeEmbeddingInBundle w hW r E)
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ r E₁)
    (p : StackOver.Hom Z₁ Z) (hp : IsFlatMorphismDMStacks p.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks p.left n)
    (q : StackOver.Hom W₁ W) (hq : IsFlatMorphismDMStacks q.left)
    (hqn : IsPureRelativeDimensionDMStacks q.left n)
    (_hsq : IsTwoCartesian q.left w₁.left w.left p.left)
    (c : StackOver.Hom (G₁.deformation.zero.toStackOver G₁.deformation.total)
        (G.deformation.zero.toStackOver G.deformation.total))
    (hcflat : IsFlatMorphismDMStacks c.left)
    (hcn : IsPureRelativeDimensionDMStacks c.left n)
    (hspec : ∀ (k : ℤ) (x : rationalChowGroup Z.X k),
      rationalChowFlatPullback G₁.coneFinite G.coneFinite c hcflat n hcn k
          (stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
            G.openFlat G.openDim k x) =
        stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite G₁.parameterFlat
          G₁.openFlat G₁.openDim (k + (n : ℤ))
          (rationalChowFlatPullback hZ₁ hZ p hp n hn k x))
    (u : StackOver.Hom (bundleTotalSpace hW₁.1 G₁.bundle) (bundleTotalSpace hW.1 G.bundle))
    (hu : IsTwoCartesian u.left (bundleProj hW₁.1 G₁.bundle).left
      (bundleProj hW.1 G.bundle).left q.left)
    (hue : IsTwoCartesian c.left G₁.embed.left G.embed.left u.left) :
    ∀ (a : ℤ),
      (normalConeBundleVirtualPullback G₁ hZ₁ (a + (n : ℤ))).comp
          (rationalChowFlatPullback hZ₁ hZ p hp n hn a) =
        (rationalChowReindex (X := W₁.X)
            (show a - (r : ℤ) + n = a + (n : ℤ) - (r : ℤ) by omega)).comp
          ((rationalChowFlatPullback hW₁ hW q hq n hqn (a - (r : ℤ))).comp
            (normalConeBundleVirtualPullback G hZ a)) := by
  intro a
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply]
  have hu' : IsFlatMorphismDMStacks u.left ∧ IsPureRelativeDimensionDMStacks u.left n :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hu) hq hqn
  have hemb := chowProperPushforward_flatPullback_of_isTwoCartesian
    (hX := G.coneFinite) (hY := G.bundleFinite) (hY' := G₁.bundleFinite)
    (hX' := G₁.coneFinite) (p := G.embed) (hp := G.embedProper)
    (g := u) (hg := hu'.1) (n := n) (hgn := hu'.2)
    (g' := c) (hg' := hcflat) (hg'n := hcn)
    (p' := G₁.embed) (hp' := G₁.embedProper) (hsq := hue) (k := a)
  let N := bundleTotalSpace hW.1 G.bundle
  let N₁ := bundleTotalSpace hW₁.1 G₁.bundle
  let π₁ : StackOver.Hom N₁ W₁ := bundleProj hW₁.1 G₁.bundle
  let Sx := stackDeformationSpecialization G.deformation hZ G.deformationFinite G.parameterFlat
    G.openFlat G.openDim a x
  let pushx := chowProperPushforward K a G.coneFinite G.bundleFinite G.embed G.embedProper Sx
  let eN : a = a - (r : ℤ) + (r : ℤ) := (Int.sub_add_cancel a (r : ℤ)).symm
  let zN := rationalChowReindex (X := N.X) eN pushx
  let Ppx := rationalChowFlatPullback hZ₁ hZ p hp n hn a x
  let S₁Ppx := stackDeformationSpecialization G₁.deformation hZ₁ G₁.deformationFinite
    G₁.parameterFlat G₁.openFlat G₁.openDim (a + (n : ℤ)) Ppx
  let push₁S := chowProperPushforward K (a + (n : ℤ)) G₁.coneFinite G₁.bundleFinite
    G₁.embed G₁.embedProper S₁Ppx
  let e3 : a + (n : ℤ) = a + (n : ℤ) - (r : ℤ) + (r : ℤ) :=
    (Int.sub_add_cancel (a + (n : ℤ)) (r : ℤ)).symm
  let zN₁ := rationalChowReindex (X := N₁.X) e3 push₁S
  let hR : a - (r : ℤ) + (n : ℤ) = a + (n : ℤ) - (r : ℤ) := by omega
  let v := rationalChowFlatPullback hW₁ hW q hq n hqn (a - (r : ℤ))
    (normalConeBundleVirtualPullback G hZ a x)
  have hemb_x : rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2 a pushx =
      chowProperPushforward K (a + (n : ℤ)) G₁.coneFinite G₁.bundleFinite G₁.embed
        G₁.embedProper
        (rationalChowFlatPullback G₁.coneFinite G.coneFinite c hcflat n hcn a Sx) :=
    LinearMap.congr_fun hemb Sx
  have hemb_x' : rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2 a pushx =
      push₁S := by
    rw [hemb_x, hspec a x]
  have hPullL :
      rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a + (n : ℤ) - (r : ℤ))
          (normalConeBundleVirtualPullback G₁ hZ₁ (a + (n : ℤ)) Ppx) = zN₁ :=
    rationalChowFlatPullback_rationalChowZeroSectionGysin W₁ hW₁ r E₁ G₁.bundle
      G₁.bundleFinite G₁.bundleFlat G₁.bundleDim (a + (n : ℤ) - (r : ℤ)) zN₁
  let h_v : a - (r : ℤ) + (r : ℤ) + (n : ℤ) = a - (r : ℤ) + (n : ℤ) + (r : ℤ) := by ring
  have hzs := rationalChowZeroSectionGysin_flatPullback_of_isTwoCartesian
    (hW := hW) (hW₁ := hW₁) (r := r) (n := n) (E := E) (E₁ := E₁)
    (bundle := G.bundle) (bundle₁ := G₁.bundle)
    (hV := G.bundleFinite) (hf := G.bundleFlat) (hr := G.bundleDim)
    (hV₁ := G₁.bundleFinite) (hf₁ := G₁.bundleFlat) (hr₁ := G₁.bundleDim)
    (q := q) (hq := hq) (hn := hqn)
    (u := u) (hu := hu'.1) (hun := hu'.2) (hsq := hu)
    (d := a - (r : ℤ)) (z := zN)
  have hv_eq :
      v = rationalChowZeroSectionGysin W₁ hW₁ r E₁ G₁.bundle G₁.bundleFinite G₁.bundleFlat
        G₁.bundleDim (a - (r : ℤ) + (n : ℤ))
        (rationalChowReindex (X := N₁.X) h_v
          (rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2
            (a - (r : ℤ) + (r : ℤ)) zN)) := hzs
  have hpull_v :
      rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a - (r : ℤ) + (n : ℤ)) v =
        rationalChowReindex (X := N₁.X) h_v
          (rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2
            (a - (r : ℤ) + (r : ℤ)) zN) := by
    rw [hv_eq]
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin W₁ hW₁ r E₁ G₁.bundle
      G₁.bundleFinite G₁.bundleFlat G₁.bundleDim (a - (r : ℤ) + (n : ℤ)) _
  have hFlatReindex_u : ∀ {a' b' : ℤ} (e : a' = b')
      (z : rationalChowGroup N.X a'),
      rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2 b'
          (rationalChowReindex (X := N.X) e z) =
        rationalChowReindex (X := N₁.X) (congrArg (fun t : ℤ => t + (n : ℤ)) e)
          (rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2 a' z) := by
    intro a' b' e z
    cases e
    rfl
  have hzu := hFlatReindex_u eN pushx
  let e2 : a + (n : ℤ) = a - (r : ℤ) + (r : ℤ) + (n : ℤ) :=
    congrArg (fun t : ℤ => t + (n : ℤ)) eN
  have hPu_z :
      rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2
          (a - (r : ℤ) + (r : ℤ)) zN =
        rationalChowReindex (X := N₁.X) e2 push₁S := by
    have hzu' : rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2
          (a - (r : ℤ) + (r : ℤ))
          (rationalChowReindex (X := N.X) eN pushx) =
        rationalChowReindex (X := N₁.X) e2
          (rationalChowFlatPullback G₁.bundleFinite G.bundleFinite u hu'.1 n hu'.2 a pushx) :=
      hzu
    exact hzu'.trans (congrArg (rationalChowReindex (X := N₁.X) e2) hemb_x')
  have hpull_v' :
      rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a - (r : ℤ) + (n : ℤ)) v =
        rationalChowReindex (X := N₁.X) (e2.trans h_v) push₁S := by
    rw [hpull_v, hPu_z, rationalChowReindex_trans]
  have hPullR :
      rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a + (n : ℤ) - (r : ℤ))
          (rationalChowReindex (X := W₁.X) hR v) =
        rationalChowReindex (X := N₁.X)
          ((e2.trans h_v).trans (congrArg (fun t : ℤ => t + (r : ℤ)) hR)) push₁S := by
    have hFlatReindex_π : ∀ {a' b' : ℤ} (e : a' = b')
        (z : rationalChowGroup W₁.X a'),
        rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim b'
            (rationalChowReindex (X := W₁.X) e z) =
          rationalChowReindex (X := N₁.X) (congrArg (fun t : ℤ => t + (r : ℤ)) e)
            (rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim a' z) := by
      intro a' b' e z
      cases e
      rfl
    have hrec := hFlatReindex_π hR v
    rw [hrec, hpull_v', rationalChowReindex_trans]
  have hPullEq :
      rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a + (n : ℤ) - (r : ℤ))
          (normalConeBundleVirtualPullback G₁ hZ₁ (a + (n : ℤ)) Ppx) =
        rationalChowFlatPullback G₁.bundleFinite hW₁ π₁ G₁.bundleFlat r G₁.bundleDim
          (a + (n : ℤ) - (r : ℤ))
          (rationalChowReindex (X := W₁.X) hR v) := by
    rw [hPullL, hPullR]
  have hZS_L := rationalChowZeroSectionGysin_rationalChowFlatPullback W₁ hW₁ r E₁ G₁.bundle
    G₁.bundleFinite G₁.bundleFlat G₁.bundleDim (a + (n : ℤ) - (r : ℤ))
    (normalConeBundleVirtualPullback G₁ hZ₁ (a + (n : ℤ)) Ppx)
  have hZS_R := rationalChowZeroSectionGysin_rationalChowFlatPullback W₁ hW₁ r E₁ G₁.bundle
    G₁.bundleFinite G₁.bundleFlat G₁.bundleDim (a + (n : ℤ) - (r : ℤ))
    (rationalChowReindex (X := W₁.X) hR v)
  exact hZS_L.symm.trans ((congrArg (rationalChowZeroSectionGysin W₁ hW₁ r E₁ G₁.bundle
    G₁.bundleFinite G₁.bundleFlat G₁.bundleDim (a + (n : ℤ) - (r : ℤ))) hPullEq).trans hZS_R)

end HodgeAtoms.Stack
