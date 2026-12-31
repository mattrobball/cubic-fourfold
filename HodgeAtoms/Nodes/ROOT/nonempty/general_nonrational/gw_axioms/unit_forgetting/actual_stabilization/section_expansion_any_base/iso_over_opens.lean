module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Basic
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u



/-- A base change of `p` along a map into the union of opens over which `p` is an isomorphism is an
isomorphism. -/
theorem isIso_of_isPullback_of_opens {X C X' Y : Scheme.{u}} {p : X ⟶ C} {ι : Type*} (U : ι → C.Opens)
    (hU : ∀ i, IsIso (pullback.snd p (U i).ι)) {u : Y ⟶ C} (hu : ∀ y, ∃ i, u y ∈ U i)
    {v : X' ⟶ X} {r : X' ⟶ Y} (sq : IsPullback v r p u) : IsIso r := by
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme.{u})
    (fun i => u ⁻¹ᵁ U i) ?_).mpr fun i => ?_
  · refine TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun y => ?_)
    obtain ⟨i, hi⟩ := hu y
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  · have h1 := (isPullback_morphismRestrict r (u ⁻¹ᵁ U i)).flip.paste_horiz sq
    have h2 := IsPullback.of_hasPullback p (U i).ι
    have hw : (u ∣_ U i) ≫ (U i).ι = (u ⁻¹ᵁ U i).ι ≫ u := morphismRestrict_ι u (U i)
    rw [← hw] at h1
    let l := h2.lift ((r ⁻¹ᵁ u ⁻¹ᵁ U i).ι ≫ v) ((r ∣_ (u ⁻¹ᵁ U i)) ≫ (u ∣_ U i))
      (by rw [h1.w, Category.assoc])
    have h3 : IsPullback l (r ∣_ (u ⁻¹ᵁ U i)) (pullback.snd p (U i).ι) (u ∣_ U i) := by
      refine IsPullback.of_right (h₁₂ := pullback.fst p (U i).ι) (h₂₂ := (U i).ι) (v₁₃ := p) ?_
        (h2.lift_snd _ _ _) h2
      rwa [h2.lift_fst]
    exact MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u}) h3 (hU i)

/-- Smoothness at a point of a composite is smoothness of the second map if the first map is an
isomorphism over an open neighbourhood of the image. -/
theorem mem_smoothLocus_of_isIso_over {X C S : Scheme.{u}} (p : X ⟶ C) (f : C ⟶ S)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation (p ≫ f)] (U : C.Opens)
    (hU : IsIso (pullback.snd p U.ι)) (x : X) (hx : p x ∈ U) (hs : p x ∈ f.smoothLocus) :
    x ∈ (p ≫ f).smoothLocus := by
  let j := pullback.fst p U.ι
  obtain ⟨w, hw⟩ : x ∈ Set.range j := by
    dsimp only [j]
    rw [Scheme.Pullback.range_fst, U.range_ι]
    exact hx
  let b := pullback.snd p U.ι ≫ U.ι
  have hb : j ≫ p = b := pullback.condition
  have hc : ∀ {W : Scheme.{u}} (a a' : W ⟶ S) [LocallyOfFinitePresentation a]
      [LocallyOfFinitePresentation a'], a = a' → a.smoothLocus = a'.smoothLocus := by
    rintro W a _ _ _ rfl
    rfl
  have h1 : j ⁻¹ᵁ (p ≫ f).smoothLocus = b ⁻¹ᵁ f.smoothLocus := by
    rw [Scheme.Hom.preimage_smoothLocus_eq, Scheme.Hom.preimage_smoothLocus_eq]
    exact hc _ _ (by rw [← hb, Category.assoc])
  have h2 : w ∈ b ⁻¹ᵁ f.smoothLocus := by
    change b w ∈ f.smoothLocus
    rw [← hb, Scheme.Hom.comp_apply, hw]
    exact hs
  rw [← h1] at h2
  change j w ∈ (p ≫ f).smoothLocus at h2
  rwa [hw] at h2

end HodgeAtoms.Stack
