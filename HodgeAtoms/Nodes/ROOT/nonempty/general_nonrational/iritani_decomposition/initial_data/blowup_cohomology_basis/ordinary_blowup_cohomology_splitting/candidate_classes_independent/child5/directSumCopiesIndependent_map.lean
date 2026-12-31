module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Copies of a linearly independent family in the summands of a direct sum,
transported by an injective linear map, remain linearly independent. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.child5.directSumCopiesIndependent_map"]
theorem directSumCopiesIndependent_map
    {R κ ι M N : Type*} [CommRing R] [DecidableEq κ]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {v : ι → M} (hv : LinearIndependent R v)
    (Φ : (DirectSum κ (fun _ : κ => M)) →ₗ[R] N) (hΦ : Function.Injective Φ)
    (w : κ × ι → N)
    (hw : ∀ (a : κ) (m : ι),
      w (a, m) = Φ (DirectSum.lof R κ (fun _ : κ => M) a (v m))) :
    LinearIndependent R w := by
  classical
  -- The family of summand inclusions is linearly independent.
  have hu : LinearIndependent R
      (fun p : κ × ι => DirectSum.lof R κ (fun _ : κ => M) p.1 (v p.2)) := by
    rw [linearIndependent_iff']
    intro s g hg p hp
    obtain ⟨a, m⟩ := p
    -- Apply the `a`-th component projection to the relation.
    have hcomp := congrArg (DirectSum.component R κ (fun _ : κ => M) a) hg
    simp only [map_sum, map_smul, map_zero] at hcomp
    have hterm : ∀ p : κ × ι,
        DirectSum.component R κ (fun _ : κ => M) a
            (DirectSum.lof R κ (fun _ : κ => M) p.1 (v p.2)) =
          if p.1 = a then v p.2 else 0 := by
      rintro ⟨b, m'⟩
      by_cases hb : b = a
      · rw [hb]
        simp [DirectSum.component.lof_self]
      · have h := LinearMap.congr_fun
          (DirectSum.component_comp_lof (R := R) (M := fun _ : κ => M) a b) (v m')
        simp only [LinearMap.comp_apply] at h
        rw [dite_eq_right hb] at h
        simp only [hb, ↓reduceIte]
        exact h
    rw [Finset.sum_congr rfl (fun p _ => by rw [hterm p])] at hcomp
    -- Restrict the sum to the `a`-copy.
    have hfilt : (∑ p ∈ s, g p • (if p.1 = a then v p.2 else (0 : M)))
        = ∑ p ∈ s.filter (fun p => p.1 = a), g p • v p.2 := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      rintro ⟨b, m'⟩ -
      by_cases hb : b = a
      · simp [hb]
      · simp [hb]
    rw [hfilt] at hcomp
    -- Reindex the filtered sum by the second component.
    have himage : (∑ p ∈ s.filter (fun p => p.1 = a), g p • v p.2)
        = ∑ m' ∈ (s.filter (fun p => p.1 = a)).image Prod.snd, g (a, m') • v m' := by
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        rintro ⟨b, m'⟩ hp
        have hb : b = a := (Finset.mem_filter.mp hp).2
        subst hb
        rfl
      · rintro ⟨b₁, m₁⟩ hp₁ ⟨b₂, m₂⟩ hp₂ h
        have hb₁ : b₁ = a := (Finset.mem_filter.mp hp₁).2
        have hb₂ : b₂ = a := (Finset.mem_filter.mp hp₂).2
        change m₁ = m₂ at h
        exact Prod.ext (hb₁.trans hb₂.symm) h
    rw [himage] at hcomp
    have hm : m ∈ (s.filter (fun p => p.1 = a)).image Prod.snd := by
      apply Finset.mem_image.mpr
      exact ⟨(a, m), Finset.mem_filter.mpr ⟨hp, rfl⟩, rfl⟩
    exact (linearIndependent_iff'.mp hv) _ (fun m' => g (a, m')) hcomp m hm
  -- Transport along the injective comparison map.
  have hker : LinearMap.ker Φ = ⊥ := LinearMap.ker_eq_bot.mpr hΦ
  have hmap := hu.map' Φ hker
  have hfun : (Φ ∘ fun p : κ × ι =>
      DirectSum.lof R κ (fun _ : κ => M) p.1 (v p.2)) = w := by
    funext ⟨a, m⟩
    simp only [Function.comp_apply]
    exact (hw a m).symm
  rw [hfun] at hmap
  exact hmap

end HodgeAtoms
