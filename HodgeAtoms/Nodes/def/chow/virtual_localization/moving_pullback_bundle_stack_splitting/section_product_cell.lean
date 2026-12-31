module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj

/-! The equality of the two ways around the first square of the splitting.

The two composites from the total stack of the biproduct bundle to the base scheme,
along the two projections of the total space and the two projections of the factors,
agree: both equal the projection of the biproduct's total stack. -/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {M : StackOver (Spec (CommRingCat.of k))}
variable (hM : IsSeparatedDMFiniteType M)
variable {r s : ℕ}
variable {E₁ : StackFiniteLocallyFreeModule M.X} {E₂ : StackFiniteLocallyFreeModule M.X}
variable {V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 r E₁}
variable {V₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 s E₂}
variable {V₁₂ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM.1 (r + s)
  (stackFiniteLocallyFree_biprod E₁ E₂)}

/-- The two composites around the square of the two projections of the total space of the
biproduct agree: both equal the projection of the biproduct's total space
(`sectionProductFst_proj` and `sectionProductSnd_proj`). -/
theorem sectionProductFirstSquare_cell :
    (sectionProductFst (V₁ := V₁) (V₁₂ := V₁₂) hM).left.vcomp
        (bundleProj hM.1 V₁).left =
      (sectionProductSnd (V₂ := V₂) (V₁₂ := V₁₂) hM).left.vcomp
        (bundleProj hM.1 V₂).left :=
  (sectionProductFst_proj hM).trans (sectionProductSnd_proj hM).symm

end HodgeAtoms.Stack
