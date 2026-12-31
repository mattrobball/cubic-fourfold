module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.new_mark_node_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.iso_over_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.marking_ideal_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_proper
import TauCeti.AlgebraicGeometry.Morphisms.Separated

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- The new section of the expansion, on which the second summand of the presentation vanishes, lies
in the smooth locus. -/
theorem expansionSheaf_newMark_smooth {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    [PrestableFamily (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase)]
    (t : S ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))
    (ht : t ≫ projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) = δ)
    (h0 : (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
          (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))).map
        (biprod.inr ≫ cokernel.π (expansionSheafMap P.total δ.ker (∏ j, (P.marking j).ker)) ≫
          eqToHom (expansionSheaf_def P.total δ.ker (∏ j, (P.marking j).ker)).symm) ≫
        projectiveBundle.universalQuotient P.total
          (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) = 0) :
    Set.range t ⊆ (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase).smoothLocus := by
  rintro _ ⟨s, rfl⟩
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have : IsProper (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) :=
    expansionProjection_isProper (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.toBase))
      hδ _ (markingIdeal_isEffectiveCartier P)
  have hts : projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) (t s) = δ s := by
    rw [← Scheme.Hom.comp_apply, ht]
  by_cases hm : ∃ i, δ s = P.marking i s
  · obtain ⟨i, hi⟩ := hm
    exact expansionSheaf_mark_smooth_of_collision P hδ
      PrestableFamily.atWorstNodalOfRelativeDimensionOne t (Or.inr h0) s hts i hi
  by_cases hs : δ s ∈ P.toBase.smoothLocus
  · obtain ⟨-, U₁, -, h₁, -, m₁⟩ := expansionProjection_isIso_opens P hδ
    refine mem_smoothLocus_of_isIso_over _ _ U₁ h₁ _ ?_ (by rw [hts]; exact hs)
    rw [hts, m₁]
    have hs' : P.toBase (δ s) = s := by
      rw [← Scheme.Hom.comp_apply, hδ]
      rfl
    exact ⟨by rw [hs']; exact hs, by rw [mem_markingIdeal_support_iff P hδ]; exact hm⟩
  · exact expansionSheaf_newMark_smooth_of_node P hδ t ht h0 s hs fun i hi => hm ⟨i, hi⟩

/-- The lifts of the old markings to the expansion, on which the first summand of the presentation
vanishes, lie in the smooth locus. -/
theorem expansionSheaf_oldMark_smooth {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n)
    {δ : S ⟶ P.total} (hδ : δ ≫ P.toBase = 𝟙 S) [δ.ker.sheaf.IsFinitePresentation]
    [(∏ j, (P.marking j).ker).sheaf.IsFinitePresentation]
    [PrestableFamily (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase)]
    (i : Fin n)
    (t : S ⟶ projectiveBundle P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))
    (ht : t ≫ projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) = P.marking i)
    (h0 : (Scheme.Modules.pullback t).map ((Scheme.Modules.pullback
          (projectiveBundle.projection P.total (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)))).map
        (biprod.inl ≫ cokernel.π (expansionSheafMap P.total δ.ker (∏ j, (P.marking j).ker)) ≫
          eqToHom (expansionSheaf_def P.total δ.ker (∏ j, (P.marking j).ker)).symm) ≫
        projectiveBundle.universalQuotient P.total
          (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) = 0) :
    Set.range t ⊆ (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) ≫ P.toBase).smoothLocus := by
  rintro _ ⟨s, rfl⟩
  have : PrestableFamily P.toBase := P.prestableFamily
  have : IsClosedImmersion δ := δ.isClosedImmersion_of_comp_eq_id hδ
  have : IsProper (projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker))) :=
    expansionProjection_isProper (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.toBase))
      hδ _ (markingIdeal_isEffectiveCartier P)
  have hts : projectiveBundle.projection P.total
      (expansionSheaf P.total δ.ker (∏ j, (P.marking j).ker)) (t s) = P.marking i s := by
    rw [← Scheme.Hom.comp_apply, ht]
  by_cases hi : P.marking i s ∈ Set.range δ
  · obtain ⟨s', hs'⟩ := hi
    have he : s' = s := by
      have h := congrArg (⇑P.toBase) hs'
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, P.marking_comp_toBase, hδ] at h
      exact h
    rw [he] at hs'
    exact expansionSheaf_mark_smooth_of_collision P hδ
      PrestableFamily.atWorstNodalOfRelativeDimensionOne t (Or.inl h0) s (hts.trans hs'.symm) i hs'
  · obtain ⟨U₀, -, h₀, -, m₀, -⟩ := expansionProjection_isIso_opens P hδ
    refine mem_smoothLocus_of_isIso_over _ _ U₀ h₀ _ ?_ ?_
    · rw [hts, m₀]
      exact hi
    · rw [hts]
      exact P.range_marking_subset_smoothLocus i ⟨s, rfl⟩

end HodgeAtoms.Stack
