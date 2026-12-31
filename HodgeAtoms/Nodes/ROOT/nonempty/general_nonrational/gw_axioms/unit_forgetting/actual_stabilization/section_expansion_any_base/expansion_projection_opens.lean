module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_away
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_off_marks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_cartier_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_cartier
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The projection of the expansion is an isomorphism over an open subset which contains every point
off the section, and over one which contains every point of a fibre in which the section is smooth and
off the markings. -/
theorem expansionProjection_isIso_opens {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation] :
    let J := ∏ j, (P.marking j).ker
    let p := projectiveBundle.projection P.total (expansionSheaf P.total δ.ker J)
    ∃ U₀ U₁ : P.total.Opens, IsIso (pullback.snd p U₀.ι) ∧ IsIso (pullback.snd p U₁.ι) ∧
      (∀ c, c ∈ U₀ ↔ c ∉ Set.range δ) ∧
      ∀ c, c ∈ U₁ ↔ δ (P.toBase c) ∈ P.toBase.smoothLocus ∧ c ∉ J.support := by
  intro J p
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have hJ : J.IsEffectiveCartier := markingIdeal_isEffectiveCartier P
  let V := δ ⁻¹ᵁ P.toBase.smoothLocus
  let U₁ : P.total.Opens := (P.toBase ⁻¹ᵁ V) ⊓ J.support.compl
  refine ⟨δ.ker.support.compl, U₁, ?_, ?_, fun c => ?_, fun c => Iff.rfl⟩
  · exact expansionProjection_isIso_off_section δ.ker J hJ _
      ((δ.ker.comap_eq_top_iff _).mpr (Scheme.Opens.ι_preimage_self _))
  · let a := pullback.fst P.toBase V.ι
    have ha : Set.range U₁.ι ⊆ Set.range a := by
      dsimp only [a]
      rw [U₁.range_ι, Scheme.Pullback.range_fst, V.range_ι]
      exact fun c hc => hc.1
    let l := IsOpenImmersion.lift a U₁.ι ha
    have hl : l ≫ a = U₁.ι := IsOpenImmersion.lift_fac _ _ _
    have : IsOpenImmersion l := by
      have : IsOpenImmersion (l ≫ a) := by rw [hl]; infer_instance
      exact IsOpenImmersion.of_comp l a
    refine expansionProjection_isIso_off_marks δ.ker J U₁.ι ?_ ?_
    · rw [← hl, Scheme.IdealSheafData.comap_comp]
      exact (section_cartier_near_smooth P.toBase δ hδ).comap l
    · refine (J.comap_eq_top_iff _).mpr (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun c => ?_))
      exact c.2.2
  · have h : (δ.ker.support : Set P.total) = Set.range δ := by
      rw [δ.support_ker, (IsClosedImmersion.isClosedEmbedding δ).isClosed_range.closure_eq]
    rw [← h]
    exact Iff.rfl

end HodgeAtoms.Stack
