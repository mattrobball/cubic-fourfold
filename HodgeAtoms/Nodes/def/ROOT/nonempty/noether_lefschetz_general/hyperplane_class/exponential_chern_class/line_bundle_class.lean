module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.SheafCohomology.ExactSequences
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_helpers

public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [manifold : IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]

section LineBundle

variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- The class `[L] ∈ H¹ (Y, O_Y^*)` of a holomorphic line bundle `L = E`: the Yoneda class of a
frame extension, independent of the choice by `frameExtension_class_well_defined`.
If `s_i = g_ij s_j` on overlaps, the frame lifts satisfy `σ_i - σ_j = f(g_ij)`.
Oka's comparison `TopCat.Sheaf.cechToH` uses `(δσ)_ij = σ_j - σ_i`, so `[L]` is the
image of the inverse transition cocycle, written `-g` in additive notation. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.line_bundle_class"]
noncomputable def lineBundleClass :
    Sheaf.H ((Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology (TopCat.of Y))).obj
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)) 1 :=
  (Classical.choice (frameExtension_class_well_defined d Y E).1).shortExact.extClass


/-- Characterization of `lineBundleClass`: for any frame extension `F` of `E`, the line bundle
class equals the Yoneda extension class of `F`. -/
theorem lineBundleClass_eq_extClass (F : FrameExtension d Y E) :
    lineBundleClass d Y E = F.shortExact.extClass :=
  (frameExtension_class_well_defined d Y E).2.2 _ F

end LineBundle

end HodgeAtoms
