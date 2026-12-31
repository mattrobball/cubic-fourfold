module

public meta import HodgeAtoms.Blueprint.Attr
public import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.Basic
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.Geometry.Manifold.SmoothEmbedding.NormalSpace.DualClass.FundamentalClass
import SymplecticGeometry.AlgebraicTopology.Singular.LocalHomology.Orientation.OpenEmbedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.holomorphic_divisor_transverse_cap.coefficient_pair

public section

open CategoryTheory Manifold Bundle Module Set TauCeti MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

variable {E H G F V P Z X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ V G}
  [TopologicalSpace Z] [ChartedSpace H Z] [IsManifold I ∞ Z]
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X] [T2Space X] [CompactSpace X]
  [ChartedSpace F X] {n : ℕ}

/-- **The fundamental class of a tube and of the ambient manifold.** The tube, as a map of pairs
from the Thom pair of the normal bundle to `(X, X ∖ f(Z))`, carries the fundamental class of the
tube to the image of the fundamental class of the compact manifold `X`. -/
theorem singularHomologyMap_tubeFundamentalClass (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W)) (hf : IsCompact (range f)) :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.singularHomologyMap ((f.tubePairIso hn hdim Φ hΦ).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n (f.tubeFundamentalClass hn hdim Φ hΦ oX hnX hK) =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) n (oX.fundamentalClass hnX) := by
  let := f.normalSpaceFiberBundle hn hdim
  have hWsub : range f ⊆ (W : Set X) :=
    SmoothEmbedding.range_subset_of_apply_zeroSection f hn hdim Φ hΦ
  have hι : (TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of W)
        (B := (Subtype.val ⁻¹' range f)ᶜ) (B' := Subtype.val ⁻¹' (range f)ᶜ) (𝟙 _)
          (fun _ hx ↦ hx)) ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ =
      TopPair.ofSubsetMap (X := TopCat.of W) (Y := TopCat.of X)
        (B := (Subtype.val ⁻¹' range f)ᶜ) (B' := (range f)ᶜ)
        (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) (fun _ hx => hx) := by
    apply TopPair.hom_ext_of_fst
    apply ConcreteCategory.hom_ext
    intro x
    rw [TopPair.Hom.fst_comp, ConcreteCategory.comp_apply]
    exact (TopPair.excisionMap_fst_apply _ _ _).trans
      ((congrArg Subtype.val (TopPair.ofSubsetMap_fst_apply _ _ x)).trans
        (TopPair.ofSubsetMap_fst_apply
          (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩) _ x).symm)
  have h1 := oX.localHomologyMap_fundamentalClassOn_comap_preimage hnX W.isOpenEmbedding'
    (j := ⟨Subtype.val, continuous_subtypeVal⟩) hf (by simpa using hWsub) hK
  rw [localHomologyMap_def, ← hι, TopPair.singularHomologyMap_comp] at h1
  refine Eq.trans ?_ (h1.trans (oX.singularHomologyπ_fundamentalClass hnX hf).symm)
  rw [TopPair.singularHomologyMap_comp]
  exact congrArg (TopPair.singularHomologyMap
    (TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) n)
    (f.singularHomologyMap_tubePairIso_hom_tubeFundamentalClass hn hdim Φ hΦ oX hnX hK)

/-- The complex form of `singularHomologyMap_tubeFundamentalClass`: the tube carries the complex
image of its fundamental class to the image of the complex fundamental class of `X`. -/
theorem singularHomologyMap_complexTubeFundamentalClass (f : SmoothEmbedding I J ∞ Z X)
    (hn : (∞ : ℕ∞ω) ≠ 0) (hdim : finrank ℝ P = finrank ℝ V - finrank ℝ E)
    {W : TopologicalSpace.Opens X}
    (Φ : letI := f.normalSpaceFiberBundle hn hdim
      TotalSpace P (fun x ↦ f.isImmersion.NormalSpace x hn) ≃ₘ^∞⟮I.prod 𝓘(ℝ, P), J⟯ W)
    (hΦ : letI := f.normalSpaceFiberBundle hn hdim
      ∀ x, (Φ (zeroSection P _ x) : X) = f x)
    (oX : HomologicalOrientation X F n) (hnX : finrank ℝ F = n)
    (hK : IsCompact (Subtype.val ⁻¹' range f : Set W)) (hf : IsCompact (range f)) :
    letI := f.normalSpaceFiberBundle hn hdim
    TopPair.singularHomologyMap ((f.tubePairIso hn hdim Φ hΦ).hom ≫
        TopPair.excisionMap (X := TopCat.of X) (W : Set X) (range f)ᶜ)
        (𝟙_ (ModuleCat.{0} ℂ)) n
        (SSetPair.restrictScalarsHomologyMap (Int.castRingHom ℂ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
          (TopPair.toSSetPair.obj (thomPair P (fun x ↦ f.isImmersion.NormalSpace x hn))) n
          (f.tubeFundamentalClass hn hdim Φ hΦ oX hnX hK)) =
      (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ).singularHomologyπ
        (𝟙_ (ModuleCat.{0} ℂ)) n (oX.fundamentalClassOver hnX ℂ) := by
  let := f.normalSpaceFiberBundle hn hdim
  rw [singularHomologyMap_restrictScalarsHomologyMap,
    singularHomologyMap_tubeFundamentalClass f hn hdim Φ hΦ oX hnX hK hf,
    HomologicalOrientation.fundamentalClassOver_def]
  exact ConcreteCategory.congr_hom (singularHomologyπ_restrictScalarsHomologyMap
    (Int.castRingHom ℂ) (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℂ))
    (TopPair.ofSubset (X := TopCat.of X) (range f)ᶜ) n) (oX.fundamentalClass hnX)

end HodgeAtoms
