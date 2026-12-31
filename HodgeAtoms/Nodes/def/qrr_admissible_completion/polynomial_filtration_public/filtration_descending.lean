module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_private.helpers_1
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_filtration_public.filtration

@[expose] public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR





variable {Γ J : Type} [AddCommMonoid Γ] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)



theorem filtration_descending (n : ℕ) :
    filtration ω degx pos (n + 1) ≤ filtration ω degx pos n := by
  set I := TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1)) with hI
  have hsub : ∀ p ∈ filtrationGenerators ω degx pos (n + 1), p ∈ I :=
    fun p hp => TwoSidedIdeal.subset_span hp
  have hle : TwoSidedIdeal.span (filtrationGenerators ω degx pos (n + 1 + 1)) ≤ I := by
    rw [TwoSidedIdeal.span_le]
    rintro p (rfl | ⟨d, hd, rfl⟩ | ⟨ℓ, hℓ, hpos, rfl⟩ | ⟨j, hj, rfl⟩)
    · have h := polyMonomial_mul degx (Γ := Γ) 1 (n + 1) 0 0
      rw [add_zero, add_comm 1] at h
      rw [← h]
      exact I.mul_mem_left _ _ (hsub _ (Or.inl rfl))
    · refine hsub _ (Or.inr (Or.inl ⟨d, le_trans ?_ hd, rfl⟩))
      push_cast
      linarith
    · by_cases h : ∀ j ∈ ℓ, pos j < n + 1
      · exact hsub _ (Or.inr (Or.inr (Or.inl ⟨ℓ, by omega, h, rfl⟩)))
      · push Not at h
        obtain ⟨j, hj, hjn⟩ := h
        obtain ⟨u, v, rfl⟩ := List.append_of_mem hj
        rw [List.map_append, List.prod_append, List.map_cons, List.prod_cons]
        exact I.mul_mem_left _ _ (I.mul_mem_right _ _
          (hsub _ (Or.inr (Or.inr (Or.inr ⟨j, hjn, rfl⟩)))))
    · exact hsub _ (Or.inr (Or.inr (Or.inr ⟨j, by omega, rfl⟩)))
  exact fun x hx => hle hx










end HodgeAtoms.QRR
