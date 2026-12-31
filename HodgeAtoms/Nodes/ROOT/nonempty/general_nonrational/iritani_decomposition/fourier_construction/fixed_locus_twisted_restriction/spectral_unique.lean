module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [Preadditive C]

/-- An operator `d` has at most one idempotent `π` with `π ≫ d = 0`, `d ≫ π = 0` and
`d + π` invertible. -/
theorem bigJFixed_spectral_idempotent_unique {N : C} {d π π' : N ⟶ N}
    (hπ : π ≫ π = π) (h₁ : π ≫ d = 0) (h₂ : d ≫ π = 0) (h₃ : IsIso (d + π))
    (hπ' : π' ≫ π' = π') (h₁' : π' ≫ d = 0) (_h₂' : d ≫ π' = 0) (h₃' : IsIso (d + π')) :
    π = π' := by
  have := h₃
  have := h₃'
  have a : π ≫ (𝟙 N - π') = 0 := by
    have h : (𝟙 N - π') ≫ (d + π') = d := by
      rw [Preadditive.sub_comp, Category.id_comp, Preadditive.comp_add, h₁', hπ', zero_add,
        add_sub_cancel_right]
    rw [← cancel_mono (d + π'), Category.assoc, zero_comp, h, h₁]
  have b : (𝟙 N - π) ≫ π' = 0 := by
    have h : (d + π) ≫ (𝟙 N - π) = d := by
      rw [Preadditive.comp_sub, Category.comp_id, Preadditive.add_comp, h₂, hπ, zero_add,
        add_sub_cancel_right]
    rw [← cancel_epi (d + π), comp_zero, ← Category.assoc, h, _h₂']
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_zero] at a
  rw [Preadditive.sub_comp, Category.id_comp, sub_eq_zero] at b
  exact a.trans b.symm

/-- Two character retracts for the same operator have the same projector. -/
theorem bigJFixed_spectral_retract_unique {A A' N : C} {d : N ⟶ N} {J : Retract A N}
    {R : Retract A' N} (hJ : bigJFixed_spectral_retract d J)
    (hR : bigJFixed_spectral_retract d R) : J.r ≫ J.i = R.r ≫ R.i := by
  obtain ⟨a₁, a₂, a₃⟩ := (bigJFixed_spectral_retract_iff d J).1 hJ
  obtain ⟨b₁, b₂, b₃⟩ := (bigJFixed_spectral_retract_iff d R).1 hR
  refine bigJFixed_spectral_idempotent_unique ?_ ?_ ?_ a₃ ?_ ?_ ?_ b₃
  · rw [Category.assoc, J.retract_assoc]
  · rw [Category.assoc, a₁, comp_zero]
  · rw [← Category.assoc, a₂, zero_comp]
  · rw [Category.assoc, R.retract_assoc]
  · rw [Category.assoc, b₁, comp_zero]
  · rw [← Category.assoc, b₂, zero_comp]

/-- Two character retracts for the same operator are isomorphic, by the inclusion of the
first followed by the retraction of the second, and every map out of the ambient object
restricts compatibly to the two summands. -/
theorem bigJFixed_spectral_vertex {A A' N B : C} {d : N ⟶ N} {J : Retract A N}
    {R : Retract A' N} (hJ : bigJFixed_spectral_retract d J)
    (hR : bigJFixed_spectral_retract d R) (φ : N ⟶ B) :
    ∃ e : A ≅ A', e.hom = J.i ≫ R.r ∧ e.inv = R.i ≫ J.r ∧ J.i ≫ φ = e.hom ≫ R.i ≫ φ := by
  have h := bigJFixed_spectral_retract_unique hJ hR
  refine ⟨⟨J.i ≫ R.r, R.i ≫ J.r, ?_, ?_⟩, rfl, rfl, ?_⟩
  · rw [Category.assoc, ← Category.assoc R.r, ← h, Category.assoc, J.retract, Category.comp_id,
      J.retract]
  · rw [Category.assoc, ← Category.assoc J.r, h, Category.assoc, R.retract, Category.comp_id,
      R.retract]
  · change J.i ≫ φ = (J.i ≫ R.r) ≫ R.i ≫ φ
    rw [Category.assoc, ← Category.assoc R.r, ← h, Category.assoc, J.retract_assoc]

/-- A retract with the same projector as a character retract is a character retract for the
same operator. -/
theorem bigJFixed_spectral_retract_of_projector {A A' N : C} {d : N ⟶ N} {P : Retract A N}
    {R : Retract A' N} (hP : bigJFixed_spectral_retract d P) (h : R.r ≫ R.i = P.r ≫ P.i) :
    bigJFixed_spectral_retract d R := by
  obtain ⟨a₁, a₂, a₃⟩ := (bigJFixed_spectral_retract_iff d P).1 hP
  refine (bigJFixed_spectral_retract_iff d R).2 ⟨?_, ?_, ?_⟩
  · have h' : R.i ≫ d = R.i ≫ (R.r ≫ R.i) ≫ d := by rw [Category.assoc, R.retract_assoc]
    rw [h', h, Category.assoc, a₁, comp_zero, comp_zero]
  · have h' : d ≫ R.r = (d ≫ R.r ≫ R.i) ≫ R.r := by
      rw [Category.assoc, Category.assoc, R.retract, Category.comp_id]
    rw [h', h, ← Category.assoc d, a₂, zero_comp, zero_comp]
  · rw [h]
    exact a₃

end HodgeAtoms.Stack
