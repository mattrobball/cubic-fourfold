module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.cone_bulk_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.nilpotent_part
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.zfree_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsConeBulkCoefficientLimit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupLaurentZFree.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_polynomial_map

public noncomputable section

open scoped TensorProduct DirectSum Classical

namespace HodgeAtoms.BlowupCoefficientRings

/-- In an actual cone-bulk structure over a graded Laurent completion with nonzero `a`-degree,
an element `x` of bidegree `(0, 0)` whose constant cone-bulk coefficient has vanishing `z`-degree
`m > 0` terms splits as `x = algebraMap ℂ A h + v` where `v` has zero constant cone-bulk
coefficient and powers tending to zero in the filtration. -/
theorem exists_const_add_pow_tendsto_of_zfree
    {du : ℤ} (hdu : du ≠ 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ x : A, x ∈ grading (0, 0) →
      (∀ (m : ℕ), 0 < m → ∀ k : ℤ,
        laur.presentation.coefficient m k (coneBulkCoefficient data 0 (0, ∅) (e x)) = 0) →
      ∃ (h : ℂ) (v : A),
        x = algebraMap ℂ A h + v ∧
        coneBulkCoefficient data 0 (0, ∅) (e v) = 0 ∧
        ∀ m : ℕ, ∃ N, ∀ n ≥ N, v ^ n ∈ F m := by
  let := laur.commRing
  let := laur.algebra
  intro e grading 𝒜 F hG hpos hfinite x hx hz
  let s : laur.carrier := coneBulkCoefficient data 0 (0, ∅) (e x)
  have hcomp : ∀ u : ℤ, u ≠ 0 → degreewiseCompletionComponent data.quotData (e x) u = 0 :=
    ((hG.1 0 0 x).mp hx).1
  have hs0 : s ∈ laur.grading 0 := by
    have hdeg := coneBulkCoefficient_mem_of_degree data 0 (e x) hcomp 0 (0, ∅)
    have h0 : (0 : ℤ) - degM 0 - (CountableSuperPolynomialAlgebra.monomialBidegree d (0, ∅)).1 = 0 := by
      simp [CountableSuperPolynomialAlgebra.monomialBidegree]
    rwa [h0] at hdeg
  let h : ℂ := laur.presentation.coefficient 0 0 s
  have h1_coeff : ∀ (j : ℕ) (k : ℤ),
      laur.presentation.coefficient j k (1 : laur.carrier) = if j = 0 ∧ k = 0 then 1 else 0 := by
    intro j k
    have h1_eq : (1 : laur.carrier) = laur.presentation.polynomialMap (LaurentPolynomial.T 0) := by
      rw [LaurentPolynomial.T_zero, map_one]
    have hT0 : ∀ (k' : ℤ) (j' : ℕ),
        ((LaurentPolynomial.T 0 : LaurentPolynomial (Polynomial ℂ)).coeff k').coeff j' ≠ 0 →
        (j' : ℤ) * 2 + k' * du = 0 := by
      intro k' j' hne
      rw [LaurentPolynomial.T_apply] at hne
      split_ifs at hne with hk'
      · subst hk'
        rw [Polynomial.coeff_one] at hne
        split_ifs at hne with hj'
        · subst hj'; simp
        · exact absurd rfl hne
      · simp at hne
    rw [h1_eq, laur.presentation.coefficient_polynomialMap_of_homogeneous 0
      (LaurentPolynomial.T 0) hT0 j k, LaurentPolynomial.T_apply]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      simp
    · rw [ite_eq_right hjk]
      by_cases hk : (0 : ℤ) = k
      · subst hk
        have hj : j ≠ 0 := fun hj0 => hjk ⟨hj0, rfl⟩
        simp [Polynomial.coeff_one, hj]
      · simp [hk]
  have hs_eq : s = algebraMap ℂ laur.carrier h := by
    apply sub_eq_zero.mp
    apply laur.presentation.eq_zero_of_coefficient
    intro j k
    rw [map_sub, Algebra.algebraMap_eq_smul_one, map_smul, h1_coeff j k, smul_eq_mul]
    by_cases hjk : j = 0 ∧ k = 0
    · obtain ⟨rfl, rfl⟩ := hjk
      simp [h]
    · rw [ite_eq_right hjk, mul_zero, sub_zero]
      by_cases hj : j = 0
      · subst hj
        have hk : k ≠ 0 := fun hk0 => hjk ⟨rfl, hk0⟩
        have hne : (0 : ℤ) ≠ (0 : ℕ) * 2 + k * du := by
          simp only [Nat.cast_zero, zero_mul, zero_add]
          exact (mul_ne_zero hk hdu).symm
        have h0 := laur.presentation.coefficient_eq_zero 0 k 0
          ((laur.presentation.degreeEquiv 0).symm ⟨s, hs0⟩) hne
        rwa [LinearEquiv.apply_symm_apply] at h0
      · exact hz j (Nat.pos_of_ne_zero hj) k
  let v : A := x - algebraMap ℂ A h
  have hv : coneBulkCoefficient data 0 (0, ∅) (e v) = 0 := by
    have hev : e v = e x - h • (1 : coneBulkCompletedAlgebra data) := by
      dsimp only [v]
      rw [map_sub, AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
    rw [hev, map_sub, map_smul, coneBulkCoefficient_one data, ← Algebra.algebraMap_eq_smul_one,
      ← hs_eq, sub_self]
  refine ⟨h, v, ?_, hv, ?_⟩
  rw [← add_sub_assoc, add_sub_cancel_left]
  exact IsActualConeBulkStructure.pow_tendsto laur data e grading 𝒜 F hG hpos hfinite v hv

/-- In an actual cone-bulk structure over a graded Laurent completion with nonzero `a`-degree,
an element `x` of bidegree `(0, 0)` satisfying `HasBulkSeries` splits as `x = algebraMap ℂ A h + v`
where `v` has zero constant cone-bulk coefficient and powers tending to zero. -/
theorem exists_const_add_pow_tendsto_of_hasBulkSeries
    {du : ℤ} (hdu : du ≠ 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ _ laur.carrier laur.commRing laur.algebra
      laur.grading M _ degM wt d)
    {A : Type} [Ring A] [Algebra ℂ A] :
    letI := laur.commRing
    letI := laur.algebra
    ∀ (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ {K : Type} [Fintype K] (τIndex : K ↪ {a : ℕ // 0 < a}) (stride : ℤ)
        (u : M → (K →₀ ℕ) → ℤ → ℂ) (x : A),
      x ∈ grading (0, 0) →
      HasBulkSeries laur data τIndex stride u (e x) →
      ∃ (h : ℂ) (v : A),
        x = algebraMap ℂ A h + v ∧
        coneBulkCoefficient data 0 (0, ∅) (e v) = 0 ∧
        ∀ m : ℕ, ∃ N, ∀ n ≥ N, v ^ n ∈ F m := by
  let := laur.commRing
  let := laur.algebra
  intro e grading 𝒜 F hG hpos hfinite K _ τIndex stride u x hx hseries
  exact exists_const_add_pow_tendsto_of_zfree hdu laur data e grading 𝒜 F hG hpos hfinite x hx
    (fun m hm k =>
      coneBulkCoefficient_zfree_of_hasBulkSeries laur data τIndex stride u (e x) hseries
        0 (0, ∅) m hm k)

/-- In an actual cone-bulk structure over `blowupLaurent ℂ r`, an element `x` of bidegree `(0, 0)`
lying in the `z`-free coefficient limit splits as `x = algebraMap ℂ A h + v` where `v` has zero
constant cone-bulk coefficient and powers tending to zero. -/
theorem exists_const_add_pow_tendsto_of_isConeBulkCoefficientLimit
    (r : ℤ) {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ} :
    letI := (blowupLaurent ℂ r).commRing
    letI := (blowupLaurent ℂ r).algebra
    ∀ (data : ConeBulkCompletionData ℂ (blowupLaurent ℂ r).carrier
        (blowupLaurent ℂ r).grading M degM wt d)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading 𝒜 F →
      (∀ β : M, β ≠ 0 → 0 < wt β) → (∀ B : ℝ, {β | wt β < B}.Finite) →
      ∀ x : A, x ∈ grading (0, 0) →
      IsConeBulkCoefficientLimit data e (blowupLaurentZFree ℂ r) x →
      ∃ (h : ℂ) (v : A),
        x = algebraMap ℂ A h + v ∧
        coneBulkCoefficient data 0 (0, ∅) (e v) = 0 ∧
        ∀ m : ℕ, ∃ N, ∀ n ≥ N, v ^ n ∈ F m := by
  let := (blowupLaurent ℂ r).commRing
  let := (blowupLaurent ℂ r).algebra
  intro data A _ _ e grading 𝒜 F hG hpos hfinite x hx hlim
  have hdu : (if Even r then (-2 : ℤ) else -1) ≠ 0 := by split_ifs <;> norm_num
  refine exists_const_add_pow_tendsto_of_zfree hdu (blowupLaurent ℂ r) data e grading 𝒜 F hG
    hpos hfinite x hx ?_
  exact (mem_blowupLaurentZFree_iff ℂ r _).mp
    (coneBulkCoefficient_mem_of_isConeBulkCoefficientLimit data e (blowupLaurentZFree ℂ r) x hlim
      0 (0, ∅))

end HodgeAtoms.BlowupCoefficientRings
