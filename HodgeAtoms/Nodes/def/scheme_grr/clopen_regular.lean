module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingImmersion
public import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.RegularImmersionGysinComposition
import StacksFrontier.AlgebraicGeometry.RegularImmersion.CodimLocal
import StacksFrontier.AlgebraicGeometry.RegularImmersion.ConormalSequence
import StacksFrontier.AlgebraicGeometry.Conormal.SmoothRank
import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveBundleFormula.RankZero
import StacksFrontier.Examples.Scheme.OuterFactorNotRegularImmersion

/-! # Open and closed pieces of a regularly embedded scheme -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace HodgeAtoms.SchemeGRR

variable {Z N X : Scheme.{u}} (j : Z ⟶ N) [IsOpenImmersion j] [IsClosedImmersion j] (i : N ⟶ X)
  [IsClosedImmersion i]

/-- An open and closed piece of a regularly embedded scheme is regularly embedded with the same
codimension. -/
theorem isRegularClosedImmersionOfCodim_clopen {r : ℕ} (h : IsRegularClosedImmersionOfCodim i r) :
    IsRegularClosedImmersionOfCodim (j ≫ i) r := by
  rw [isRegularClosedImmersionOfCodim_iff_kerGeneratedBy]
  intro x hx
  obtain ⟨z, rfl⟩ := ((j ≫ i).isClosedEmbedding.isClosed_range.closure_eq ▸ hx :
    x ∈ Set.range (j ≫ i))
  obtain ⟨O, hO, hOj⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp j.isOpenEmbedding.isOpen_range
  obtain ⟨U₀, hxU₀, f, hreg, hgen⟩ := h ((j ≫ i) z) ((Stacks.AlgebraicGeometry.mem_idealQuotientSupport_definingIdealOfHom_iff
    i _).mpr (subset_closure ⟨j z, (Scheme.Hom.comp_apply j i z).symm⟩))
  have hzO : (j ≫ i) z ∈ (⟨O, hO⟩ : X.Opens) := by
    have : j z ∈ i ⁻¹' O := hOj ▸ ⟨z, rfl⟩
    exact this
  obtain ⟨V, hV, hxV, hVU₀⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show (j ≫ i) z ∈ U₀ ⊓ (⟨O, hO⟩ : X.Opens) from ⟨hxU₀, hzO⟩)
  have hle : V ≤ U₀ := hVU₀.trans inf_le_left
  have hr : i ⁻¹ᵁ V ≤ j.opensRange := fun y hy => by
    have : y ∈ i ⁻¹' O := (hVU₀ hy).2
    rw [hOj] at this
    exact this
  have := j.isIso_app (i ⁻¹ᵁ V) hr
  refine ⟨⟨V, hV⟩, hxV, r, fun k => X.presheaf.map (homOfLE hle).op (f k), ?_, rfl,
    isWeaklyRegular_of_isRegularSequenceOn X V hV _
      (isRegularSequenceOn_of_le X.toRingedSpace hle f hreg)⟩
  rw [← Stacks.AlgebraicGeometry.ker_app_eq_span_range i hV _ (isGeneratedByOn_of_le U₀ f hgen V hle), Scheme.Hom.comp_app]
  ext s
  rw [RingHom.mem_ker, RingHom.mem_ker]
  exact map_eq_zero_iff (j.app (i ⁻¹ᵁ V)).hom
    ((ConcreteCategory.isIso_iff_bijective (j.app (i ⁻¹ᵁ V))).mp this).1

/-- The conormal sheaf of an open and closed piece is the restriction of the conormal sheaf. -/
theorem conormalModule_clopen : Nonempty (conormalModule (j ≫ i) ≅
    (Scheme.Modules.pullback j).obj (conormalModule i)) := by
  have hj : IsH1RegularImmersion j := isH1RegularImmersion_of_isKoszulRegularImmersion j
    (isKoszulRegularImmersion_of_isRegularImmersion j
      (Stacks.Examples.isRegularImmersion_of_isOpenImmersion j))
  have hS := conormalSequence_shortExact j i hj
  have hz : IsZero (Stacks.Immersion.conormalSequenceShortComplex j i).X₃ := by
    have : SmoothOfRelativeDimension 0 (j ≫ 𝟙 N) := by
      rw [Category.comp_id]
      infer_instance
    exact @Stacks.Chow.isZero_of_isFiniteLocallyFreeOfRank_zero _ _
      (Stacks.Conormal.isFiniteLocallyFreeOfRank_conormalSheaf_of_smoothOfRelativeDimension j (𝟙 N) 0 0)
  have := hS.mono_f
  have := hS.exact.epi_f (hz.eq_of_tgt _ _)
  have := isIso_of_mono_of_epi (Stacks.Immersion.conormalSequenceShortComplex j i).f
  exact ⟨(asIso (Stacks.Immersion.conormalSequenceShortComplex j i).f).symm⟩

end HodgeAtoms.SchemeGRR
