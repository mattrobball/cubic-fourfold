module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers
import TauCeti.LinearAlgebra.LinearEquiv.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of a zero-section Gysin class along the base map `q` is the zero-section
Gysin class of the flat pullback along the induced bundle-total-space map `u`, for a 2-Cartesian
square of bundle projections. -/
theorem rationalChowZeroSectionGysin_flatPullback_of_isTwoCartesian {K : Type u} [Field K]
    {W W₁ : StackOver (Spec (CommRingCat.of K))}
    (hW : IsSeparatedDMFiniteType W) (hW₁ : IsSeparatedDMFiniteType W₁)
    (r n : ℕ) (E : StackFiniteLocallyFreeModule W.X) (E₁ : StackFiniteLocallyFreeModule W₁.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 r E)
    (bundle₁ : AlgebraicVectorBundleTotalSpaceZeroSection W₁.X hW₁.1 r E₁)
    (hV : IsSeparatedDMFiniteType (bundleTotalSpace hW.1 bundle))
    (hf : IsFlatMorphismDMStacks (bundleProj hW.1 bundle).left)
    (hr : IsPureRelativeDimensionDMStacks (bundleProj hW.1 bundle).left r)
    (hV₁ : IsSeparatedDMFiniteType (bundleTotalSpace hW₁.1 bundle₁))
    (hf₁ : IsFlatMorphismDMStacks (bundleProj hW₁.1 bundle₁).left)
    (hr₁ : IsPureRelativeDimensionDMStacks (bundleProj hW₁.1 bundle₁).left r)
    (q : StackOver.Hom W₁ W) (hq : IsFlatMorphismDMStacks q.left)
    (hn : IsPureRelativeDimensionDMStacks q.left n)
    (u : StackOver.Hom (bundleTotalSpace hW₁.1 bundle₁) (bundleTotalSpace hW.1 bundle))
    (hu : IsFlatMorphismDMStacks u.left) (hun : IsPureRelativeDimensionDMStacks u.left n)
    (hsq : IsTwoCartesian u.left (bundleProj hW₁.1 bundle₁).left
      (bundleProj hW.1 bundle).left q.left)
    (d : ℤ)
    (z : rationalChowGroup (bundleTotalSpace hW.1 bundle).X (d + (r : ℤ))) :
    rationalChowFlatPullback hW₁ hW q hq n hn d
        (rationalChowZeroSectionGysin W hW r E bundle hV hf hr d z) =
      rationalChowZeroSectionGysin W₁ hW₁ r E₁ bundle₁ hV₁ hf₁ hr₁ (d + (n : ℤ))
        (rationalChowReindex (show d + (r : ℤ) + (n : ℤ) = d + (n : ℤ) + (r : ℤ) by ring)
          (rationalChowFlatPullback hV₁ hV u hu n hun (d + (r : ℤ)) z)) := by
  let V := bundleTotalSpace hW.1 bundle
  let V₁ := bundleTotalSpace hW₁.1 bundle₁
  let π : StackOver.Hom V W := bundleProj hW.1 bundle
  let π₁ : StackOver.Hom V₁ W₁ := bundleProj hW₁.1 bundle₁
  have hgys : ∀ (e : ℤ) (w : rationalChowGroup V.X (e + (r : ℤ))),
      rationalChowFlatPullback hV hW π hf r hr e
        (rationalChowZeroSectionGysin W hW r E bundle hV hf hr e w) = w :=
    fun e w =>
      rationalChowFlatPullback_rationalChowZeroSectionGysin W hW r E bundle hV hf hr e w
  have hgys₁ : ∀ (e : ℤ) (w : rationalChowGroup V₁.X (e + (r : ℤ))),
      rationalChowFlatPullback hV₁ hW₁ π₁ hf₁ r hr₁ e
        (rationalChowZeroSectionGysin W₁ hW₁ r E₁ bundle₁ hV₁ hf₁ hr₁ e w) = w :=
    fun e w =>
      rationalChowFlatPullback_rationalChowZeroSectionGysin W₁ hW₁ r E₁ bundle₁ hV₁ hf₁ hr₁ e w
  have hleft : ∀ (w : rationalChowGroup W₁.X (d + (n : ℤ))),
      rationalChowZeroSectionGysin W₁ hW₁ r E₁ bundle₁ hV₁ hf₁ hr₁ (d + (n : ℤ))
        (rationalChowFlatPullback hV₁ hW₁ π₁ hf₁ r hr₁ (d + (n : ℤ)) w) = w :=
    fun w =>
      rationalChowZeroSectionGysin_rationalChowFlatPullback W₁ hW₁ r E₁ bundle₁ hV₁ hf₁ hr₁
        (d + (n : ℤ)) w
  have hinj : Function.Injective
      (rationalChowFlatPullback hV₁ hW₁ π₁ hf₁ r hr₁ (d + (n : ℤ))) :=
    Function.LeftInverse.injective hleft
  apply hinj
  have hw := hgys₁ (d + (n : ℤ))
    (rationalChowReindex (X := V₁.X)
      (show d + (r : ℤ) + (n : ℤ) = d + (n : ℤ) + (r : ℤ) by ring)
      (rationalChowFlatPullback hV₁ hV u hu n hun (d + (r : ℤ)) z))
  refine Eq.trans ?_ hw.symm
  obtain ⟨cell⟩ := hsq.twoCell
  have hcell : @Iso (V₁.X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (Over.homMk (π₁.left ≫ q.left)
        (by rw [Category.assoc, Over.w q, Over.w π₁])).left
      (Over.homMk (u.left ≫ π.left)
        (by rw [Category.assoc, Over.w π, Over.w u])).left := cell.symm
  obtain ⟨hφ₁flat, hφ₁dim, hcomp₁⟩ := rationalChowFlatPullback_comp hV₁ hW₁ hW π₁ q hf₁ hq r n hr₁ hn d
  obtain ⟨hφ₂flat, hφ₂dim, hcomp₂⟩ := rationalChowFlatPullback_comp hV₁ hV hW u π hu hf n r hun hr d
  have hz₁ := hcomp₁ (rationalChowZeroSectionGysin W hW r E bundle hV hf hr d z)
  have hz₂ := hcomp₂ (rationalChowZeroSectionGysin W hW r E bundle hV hf hr d z)
  rw [hgys] at hz₂
  have hfgapply : ∀ w : rationalChowGroup W.X d,
      rationalChowFlatPullback hV₁ hW
          (Over.homMk (π₁.left ≫ q.left)
            (by rw [Category.assoc, Over.w q, Over.w π₁]))
          hφ₁flat (n + r) hφ₁dim d w =
        rationalChowReindex (show d + ((r + n : ℕ) : ℤ) = d + ((n + r : ℕ) : ℤ) by
          rw [Nat.add_comm r n])
          (rationalChowFlatPullback hV₁ hW
            (Over.homMk (u.left ≫ π.left)
              (by rw [Category.assoc, Over.w π, Over.w u]))
            hφ₂flat (r + n) hφ₂dim d w) := by
    intro w
    have hφ₂dim' : IsPureRelativeDimensionDMStacks
        (Over.homMk (u.left ≫ π.left)
          (by rw [Category.assoc, Over.w π, Over.w u])).left (n + r) :=
      (Nat.add_comm r n) ▸ hφ₂dim
    have hdm := LinearMap.congr_fun
      (dmFlatPullbackIsoInvariance hV₁ hW
        (Over.homMk (π₁.left ≫ q.left)
          (by rw [Category.assoc, Over.w q, Over.w π₁]))
        (Over.homMk (u.left ≫ π.left)
          (by rw [Category.assoc, Over.w π, Over.w u]))
        hcell hφ₁flat hφ₂flat (n + r) hφ₁dim hφ₂dim' d) w
    exact hdm.trans
      (rationalChowFlatPullback_dimension_transport hV₁ hW
        (Over.homMk (u.left ≫ π.left)
          (by rw [Category.assoc, Over.w π, Over.w u]))
        hφ₂flat (Nat.add_comm r n) hφ₂dim hφ₂dim' d w).symm
  calc rationalChowFlatPullback hV₁ hW₁ π₁ hf₁ r hr₁ (d + (n : ℤ))
        (rationalChowFlatPullback hW₁ hW q hq n hn d
          (rationalChowZeroSectionGysin W hW r E bundle hV hf hr d z))
      = rationalChowReindex (show d + ((n + r : ℕ) : ℤ) = d + (n : ℤ) + (r : ℤ) by omega)
          (rationalChowFlatPullback hV₁ hW
            (Over.homMk (π₁.left ≫ q.left)
              (by rw [Category.assoc, Over.w q, Over.w π₁]))
            hφ₁flat (n + r) hφ₁dim d
            (rationalChowZeroSectionGysin W hW r E bundle hV hf hr d z)) := hz₁.symm
    _ = rationalChowReindex (show d + (r : ℤ) + (n : ℤ) = d + (n : ℤ) + (r : ℤ) by ring)
          (rationalChowFlatPullback hV₁ hV u hu n hun (d + (r : ℤ)) z) := by
        rw [hfgapply]
        rw [← hz₂]
        simp [rationalChowReindex]

end HodgeAtoms.Stack
