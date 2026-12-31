module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Linearization
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.compact_line_bundle_zero_locus_top_c1.oriented_rank_two_euler_zero_locus_poincare_dual.transverse_section_thom_on_tube_fiber

@[expose] public section

open Bundle
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "ℤₗ" => ModuleCat.of ℤ (ULift ℤ)

/-- Pulling the oriented Thom class of `E` back along the section and then along a map from
`TauCeti.thomPair F N` gives the oriented Thom class of the pullback bundle `N`. The fiber
derivative followed by `TauCeti.sectionLinearization` at the corresponding zero must be the
inverse linear trivialization of the fiber of `N`. -/
@[blueprint "transverse_section_thom_on_tube"]
theorem transverseSectionThomOnTube
    {n r : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ M]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : M → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
    [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)]
    [FiberBundle F E] [VectorBundle ℝ F E]
    [ContMDiffVectorBundle ∞ F E 𝓘(ℝ, Fin n → ℝ)]
    (s : ContMDiffSection 𝓘(ℝ, Fin n → ℝ) F ∞ E)
    (o : TauCeti.VectorBundleOrientation F E (Fin (r + 1)))
    (hF : Module.finrank ℝ F = r + 1)
    (Z : Set M) (i : C(↥Z, M))
    (hzero : ∀ z : ↥Z, s (i z) = 0)
    (hne : ∀ x ∉ Z, s x ≠ 0) :
    let N := (⇑i) *ᵖ E
    let verticalDerivative := fun z : ↥Z =>
      TauCeti.sectionLinearization (F := F) 𝓘(ℝ, Fin n → ℝ) id (fun x : M => s x) (i z)
    ∀ (τ : TauCeti.thomPair F N ⟶ TopPair.ofSubset (Zᶜ : Set (TopCat.of M))),
      (∀ z : ↥Z, (TopPair.Hom.fst τ) (zeroSection F N z) = i z) →
      (∀ z : ↥Z, ∃ d : F →L[ℝ] (Fin n → ℝ),
        HasMFDerivAt (M := F) (M' := M) 𝓘(ℝ, F) 𝓘(ℝ, Fin n → ℝ)
          (fun v : F => (TopPair.Hom.fst τ (TotalSpace.mk' F z
            ((trivializationAt F N z).symmL ℝ z v)) : M)) 0 d ∧
        ∀ v : F, verticalDerivative z (d v) = (trivializationAt F N z).symmL ℝ z v) →
      let σ := TauCeti.thomPairMapOfNeZero
        ⟨fun x : M => TotalSpace.mk' F x (s x), s.contMDiff.continuous⟩ hne
      TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) τ (r + 1)
        (TopPair.singularCohomologyMap (R := ℤₗ) (k := ℤ) (M := ℤₗ) σ (r + 1)
          (o.thomClass hF)) =
        (o.pullback i).thomClass hF := by
  dsimp only
  intro τ hτ hderiv
  let σ := TauCeti.thomPairMapOfNeZero
    ⟨fun x : M => TotalSpace.mk' F x (s x), s.contMDiff.continuous⟩ hne
  refine (TauCeti.VectorBundleOrientation.eq_thomClass_iff (o.pullback i) hF _).2 ?_
  intro e _ z hz
  exact transverseSectionThomOnTube_fiber s o hF Z i hzero hne τ hτ hderiv e z hz

end HodgeAtoms
