module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import Mathlib.AlgebraicGeometry.PullbackCarrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_projection_away

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits TauCeti.AlgebraicGeometry.ProjectiveBundles

/-- Once the section lifts, the expansion projection is surjective. -/
theorem expansionProjection_surjective {C S : Scheme.{u}} (δ : S ⟶ C) [IsClosedImmersion δ]
    (J : C.IdealSheafData) [δ.ker.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation]
    (hJ : J.IsEffectiveCartier) (l : S ⟶ projectiveBundle C (expansionSheaf C δ.ker J))
    (hl : l ≫ projectiveBundle.projection C (expansionSheaf C δ.ker J) = δ) :
    Surjective (projectiveBundle.projection C (expansionSheaf C δ.ker J)) := by
  let p := projectiveBundle.projection C (expansionSheaf C δ.ker J)
  constructor
  intro x
  by_cases hx : x ∈ δ.ker.support
  · change x ∈ (δ.ker.support : Set C) at hx
    rw [δ.support_ker, (IsClosedImmersion.isClosedEmbedding δ).isClosed_range.closure_eq] at hx
    obtain ⟨s, rfl⟩ := hx
    exact ⟨l s, by rw [← Scheme.Hom.comp_apply, hl]⟩
  · let V : C.Opens := δ.ker.support.compl
    have : IsIso (pullback.snd p V.ι) :=
      expansionProjection_isIso_off_section δ.ker J hJ V.ι
        ((δ.ker.comap_eq_top_iff V.ι).mpr V.ι_preimage_self)
    have h : (⟨x, hx⟩ : V.toScheme) ∈ Set.range (pullback.snd p V.ι) :=
      (pullback.snd p V.ι).surjective _
    rw [Scheme.Pullback.range_snd] at h
    exact h

end HodgeAtoms.Stack
