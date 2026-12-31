module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.mem_grading_of_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_bulk_series_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.coefficient_realization

public section

open scoped Classical
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {a : ℕ // 0 < a}
local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- Given a sparse `z`-free scalar family `v b nu k` supported in fixed total degree `w` and
parity `p` (with `du ≠ 0`), there exists an element `x ∈ grading (w, p)` of an actual cone-bulk
structure whose Laurent coefficients are `v b nu k` at `j = 0` and `0` for `j > 0`. -/
theorem exists_coneBulk_of_scalarFamily
    {du : ℤ} (hdu : du ≠ 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      (_hfin : ∀ B : ℝ, {b : M | wt b < B}.Finite)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_hG : IsActualConeBulkStructure data e grading parity F)
      (w : ℤ) (p : ZMod 2)
      (v : M → BulkIdx[d] → ℤ → ℂ)
      (_hv : ∀ b nu k, v b nu k ≠ 0 →
        k * du + degM b + (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1 = w ∧
        (CountableSuperPolynomialAlgebra.monomialBidegree d nu).2 = p),
      ∃ x : A, x ∈ grading (w, p) ∧
        ∀ b nu j k,
          laur.presentation.coefficient j k (coneBulkCoefficient data b nu (e x)) =
            if j = 0 then v b nu k else 0 := by
  classical
  let : CommRing laur.carrier := laur.commRing
  let : Algebra ℂ laur.carrier := laur.algebra
  intro data hfin A _ _ e grading _ parity F hG w p v hv
  let c : M → BulkIdx[d] → laur.carrier := fun b nu =>
    if h : ∃ k₀ : ℤ, v b nu k₀ ≠ 0 then
      let k₀ := Classical.choose h
      laur.presentation.polynomialMap (AddMonoidAlgebra.single k₀ (Polynomial.C (v b nu k₀)))
    else 0
  have hc : ∀ b nu,
      c b nu ∈ laur.grading (w - degM b - (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1) := by
    intro b nu
    dsimp only [c]
    split_ifs with h
    · set k₀ := Classical.choose h
      have hk₀ : v b nu k₀ ≠ 0 := Classical.choose_spec h
      have hdeg : k₀ * du = w - degM b - (CountableSuperPolynomialAlgebra.monomialBidegree d nu).1 := by
        have h1 := (hv b nu k₀ hk₀).1
        linarith
      rw [← hdeg]
      exact (laurentMono_spec laur.presentation k₀ (v b nu k₀)).1
    · exact Submodule.zero_mem _
  have hcoeff : ∀ b nu j k,
      laur.presentation.coefficient j k (c b nu) = if j = 0 then v b nu k else 0 := by
    intro b nu j k
    dsimp only [c]
    by_cases h : ∃ k₀ : ℤ, v b nu k₀ ≠ 0
    · rw [dite_eq_left h]
      set k₀ := Classical.choose h
      have hk₀ : v b nu k₀ ≠ 0 := Classical.choose_spec h
      rw [(laurentMono_spec laur.presentation k₀ (v b nu k₀)).2 j k]
      by_cases hj : j = 0
      · subst hj
        by_cases hk : k = k₀
        · subst hk; simp
        · simp only [true_and, hk, ↓reduceIte]
          symm
          by_contra hne
          have h1 := (hv b nu k hne).1
          have h2 := (hv b nu k₀ hk₀).1
          have hmul : k * du = k₀ * du := by linarith
          exact hk (mul_right_cancel₀ hdu hmul)
      · simp [hj]
    · rw [dite_eq_right h, map_zero]
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte]
        symm
        by_contra hne
        exact h ⟨k, hne⟩
      · simp [hj]
  obtain ⟨y, hy⟩ := exists_coneBulkCoefficient data hfin w c hc
  refine ⟨e.symm y, ?_, ?_⟩
  · refine mem_grading_of_laurentCoefficients laur data e grading parity F hG w p (e.symm y) ?_
    intro b nu j k hne
    rw [AlgEquiv.apply_symm_apply, hy b nu, hcoeff b nu j k] at hne
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte] at hne
      have hrec := hv b nu k hne
      refine ⟨?_, hrec.2⟩
      simpa using hrec.1
    · simp only [hj, ↓reduceIte] at hne
      exact absurd rfl hne
  · intro b nu j k
    rw [AlgEquiv.apply_symm_apply, hy b nu, hcoeff b nu j k]

end HodgeAtoms
