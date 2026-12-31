module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.concrete_coefficients.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.canonical_monomial_of_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.coefficient_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.filtration_limit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_signs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers

public section
open scoped TensorProduct Classical
namespace HodgeAtoms
open BlowupCoefficientRings
/-- Every scalar Laurent letter has a homogeneous lift with the prescribed signed coefficients. -/
theorem finiteSlice_pole_scalar
    {du : ℤ} (hd : du < 0) (laur : LaurentGradedCompletionData ℂ 2 du)
    {M Λ : Type} [AddCommMonoid M] [AddCommGroup Λ]
    {degM : M →+ ℤ} {wt : M →+ ℝ} {db : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt db)
    :
    letI := laur.commRing
    letI := laur.algebra
    ∀ {A : Type} [Ring A] [Algebra ℂ A]
    (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
    (grading : ℤ × ZMod 2 → Submodule ℂ A)
    (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
    (hs : IsActualConeBulkStructure data e grading parity F)
    {J : Type} [LinearOrder J]
    (val : M → Λ) (enum : J ≃ {a : ℕ // 0 < a})
    (hval : Function.Injective val) (hzero : val 0 = 0) (k : ℤ) (a : ℂ),
    ∃ x ∈ grading (k * du + degM 0,0), ∀ n l m,
      productCoeffLinear laur data e val enum n l m x =
        if n = 0 ∧ l = (0,k) ∧ m = 0 then a else 0 := by
  letI := laur.commRing
  letI := laur.algebra
  intro A _ _ e grading parity F hs J _ val enum hval hzero k a
  obtain ⟨s,_,hs'⟩ := exists_laurentCoefficient du hd laur (k * du)
    (fun n j => if n = 0 ∧ j = k then 1 else 0) (by
      intro n j h
      split at h
      · rename_i h0
        simp [h0.1,h0.2]
      · exact (h rfl).elim)
  let x := e.symm (degreewiseCompletionCanonicalMap data.quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1))
  have hcoef (b : M) (ν) (n : ℕ) (j : ℤ) :
      laur.presentation.coefficient n j (coneBulkCoefficient data b ν (e x)) =
        if b = 0 ∧ ν = (0, ∅) ∧ n = 0 ∧ j = k then 1 else 0 := by
    dsimp only [x]
    rw [AlgEquiv.apply_symm_apply, coneBulkCoefficient_scalC laur data]
    simp only [Prod.mk.injEq]
    by_cases h : b = 0 ∧ ν = (0,∅)
    · rw [if_pos h, hs']
      simp [h.1,h.2]
    · rw [if_neg h, map_zero, if_neg (fun t => h ⟨t.1,t.2.1⟩)]
  have hx := (coneBulk_mem_grading_and_filtration_of_laurentCoefficient laur data
    e grading parity F hs x 0 k hcoef).1
  refine ⟨a • x, (grading _).smul_mem a hx, ?_⟩
  rintro n ⟨p,j⟩ m
  have hh : productCoeffFun laur data e val enum n (p,j) m x =
      productCoeffFun laur data e val enum n (p,j-k) m 1 := by
    have hc (b : M) (ν) :
        laur.presentation.coefficient n j (coneBulkCoefficient data b ν (e x)) =
        laur.presentation.coefficient n (j-k) (coneBulkCoefficient data b ν (e 1)) := by
      rw [hcoef, map_one, coneBulkCoefficient_one_eq_ite]
      by_cases h : b = 0 ∧ ν = (0,∅)
      · skip
        simp [laurentCoefficient_one, sub_eq_zero, h.1,h.2]
      · skip
        rw [if_neg h, map_zero, if_neg (fun t => h ⟨t.1,t.2.1⟩)]
    simp only [productCoeffFun_eq, hc]
  rw [map_smul, productCoeffLinear_apply, hh, productCoeffFun_one laur data e val enum
    n (p,j-k) m hval hzero]
  simp [Prod.ext_iff, sub_eq_zero]
end HodgeAtoms
