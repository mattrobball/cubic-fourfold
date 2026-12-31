module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_canonical_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_trunc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.euler_intertwining.child1.cone_bulk_z_coefficient_ext.coefficient_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api

public section

namespace HodgeAtoms

open scoped TensorProduct
open BlowupCoefficientRings

/-- The image of `z^j a^k` has degree `2 j + k degA`. -/
private theorem polynomialMap_monomial_mem {degA : ℤ} {K : Type} [CommRing K] [Algebra ℂ K]
    {G : ℤ → Submodule ℂ K} (p : LaurentCompletionPresentation ℂ 2 degA K G) (j : ℕ) (k : ℤ) :
    p.polynomialMap (LaurentPolynomial.C (Polynomial.X ^ j) * LaurentPolynomial.T k) ∈
      G ((j : ℤ) * 2 + k * degA) := by
  have hhom : ∀ (k' : ℤ) (j' : ℕ),
      ((LaurentPolynomial.C ((Polynomial.X : Polynomial ℂ) ^ j) *
        LaurentPolynomial.T k).coeff k').coeff j' ≠ 0 →
      (j' : ℤ) * 2 + k' * degA = (j : ℤ) * 2 + k * degA := by
    intro k' j' hne
    rw [LaurentPolynomial.coeff_C_mul_T] at hne
    by_cases hk : k = k'
    · rw [ite_eq_left hk, Polynomial.coeff_X_pow] at hne
      by_cases hj : j' = j
      · rw [hj, hk]
      · rw [ite_eq_right hj] at hne
        exact absurd rfl hne
    · rw [ite_eq_right hk] at hne
      exact absurd (Polynomial.coeff_zero j') hne
  rw [p.polynomialMap_eq _ ⟨_, hhom⟩]
  exact (p.degreeEquiv _ _).2

/-- Let two Laurent completions map to the same algebra `T` compatibly on Laurent polynomials, and
let the first be detected in a cone-and-bulk completion. If `1 - z^n a²` is invertible in the second
completion, where `n` is minus the degree of `a` there, then it is invertible in the first. -/
theorem exists_inv_one_sub_of_laurentScalar {T : Type} [Ring T] [Algebra ℂ T] {degA₁ degA₂ : ℤ}
    (hdegA₂ : degA₂ < 0) {K₁ K₂ : Type} [CommRing K₁] [Algebra ℂ K₁] [CommRing K₂] [Algebra ℂ K₂]
    {G₁ : ℤ → Submodule ℂ K₁} {G₂ : ℤ → Submodule ℂ K₂}
    (p₁ : LaurentCompletionPresentation ℂ 2 degA₁ K₁ G₁)
    (p₂ : LaurentCompletionPresentation ℂ 2 degA₂ K₂ G₂)
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ K₁ G₁ C degC wt d)
    (S₁ : K₁ →ₐ[ℂ] T) (S₂ : K₂ →ₐ[ℂ] T)
    (ψ : T →ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData)
    (hS : ∀ q, S₁ (p₁.polynomialMap q) = S₂ (p₂.polynomialMap q))
    (hψ : ∀ f, ψ (S₁ f) = degreewiseCompletionCanonicalMap data.quotData
      ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1)) :
    ∃ τ : K₁, τ * (1 - p₁.polynomialMap
      (LaurentPolynomial.C (Polynomial.X ^ degA₂.natAbs) * LaurentPolynomial.T 2)) = 1 := by
  obtain ⟨τ₂, hτ₂, -⟩ := exists_one_sub_zpow_asq_inv hdegA₂ p₂ degA₂.natAbs (by omega)
  have hT : S₂ τ₂ - S₂ τ₂ * S₁ (p₁.polynomialMap
      (LaurentPolynomial.C (Polynomial.X ^ degA₂.natAbs) * LaurentPolynomial.T 2)) = 1 := by
    have h := congrArg S₂ hτ₂
    rw [map_mul, map_sub, map_one, mul_sub, mul_one] at h
    rw [hS]
    exact h
  have hc := congrArg (fun x => coneBulkCoefficient data 0 (0, ∅) (ψ x)) hT
  have hmul := coneBulkCoefficient_mul_scalar data 0 (0, ∅) _
    ⟨_, polynomialMap_monomial_mem p₁ degA₂.natAbs 2⟩ (ψ (S₂ τ₂))
  refine ⟨coneBulkCoefficient data 0 (0, ∅) (ψ (S₂ τ₂)), ?_⟩
  rw [mul_sub, mul_one, ← hmul, ← hψ, ← map_mul, ← map_sub, ← map_sub]
  refine hc.trans ?_
  rw [map_one]
  exact coneBulkCoefficient_one data

/-- Let two Laurent completions with the same negative degree of `a` map to the same algebra `T`
compatibly on Laurent polynomials, and let the second be detected in a cone-and-bulk completion.
Then every value of the first map is a value of the second. -/
theorem exists_transfer_of_laurentScalar {T : Type} [Ring T] [Algebra ℂ T] {degA : ℤ}
    (hdegA : degA < 0) {K₁ K₂ : Type} [CommRing K₁] [Algebra ℂ K₁] [CommRing K₂] [Algebra ℂ K₂]
    {G₁ : ℤ → Submodule ℂ K₁} {G₂ : ℤ → Submodule ℂ K₂}
    (p₁ : LaurentCompletionPresentation ℂ 2 degA K₁ G₁)
    (p₂ : LaurentCompletionPresentation ℂ 2 degA K₂ G₂)
    {C : Type} [AddCommMonoid C] {degC : C →+ ℤ} {wt : C →+ ℝ} {d : {k : ℕ // 0 < k} → ℕ}
    (data : ConeBulkCompletionData ℂ K₂ G₂ C degC wt d)
    (S₁ : K₁ →ₐ[ℂ] T) (S₂ : K₂ →ₐ[ℂ] T)
    (ψ : T →ₐ[ℂ] degreewiseBulkCoordinateCompletion data.quotData)
    (hS : ∀ q, S₁ (p₁.polynomialMap q) = S₂ (p₂.polynomialMap q))
    (hψ : ∀ f, ψ (S₂ f) = degreewiseCompletionCanonicalMap data.quotData
      ((f ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] 1))
    (hinj : Function.Injective ψ) :
    ∃ τ : K₁ → K₂, ∀ f : K₁, S₁ f = S₂ (τ f) := by
  obtain ⟨τ, hτ, hadd⟩ := exists_coefficient_transfer hdegA p₁ p₂
  have hn : ((degA.natAbs : ℕ) : ℤ) = -degA := by omega
  -- the monomial `u M = z^(n M) a^(2 M)`
  let u : ℕ → LaurentPolynomial (Polynomial ℂ) := fun M =>
    LaurentPolynomial.C (Polynomial.X ^ (degA.natAbs * M)) * LaurentPolynomial.T (2 * (M : ℤ))
  have hpoly : ∀ q, τ (p₁.polynomialMap q) = p₂.polynomialMap q := fun q =>
    sub_eq_zero.mp (p₂.eq_zero_of_coefficient _ fun j k => by
      rw [map_sub, hτ, coefficient_polynomialMap hdegA, coefficient_polynomialMap hdegA, sub_self])
  have hmul : ∀ (M : ℕ) (h : K₁),
      τ (p₁.polynomialMap (u M) * h) = p₂.polynomialMap (u M) * τ h := fun M h =>
    sub_eq_zero.mp (p₂.eq_zero_of_coefficient _ fun j k => by
      rw [map_sub, hτ, coefficient_polynomialMap_monomial_mul_general hdegA p₁,
        coefficient_polynomialMap_monomial_mul_general hdegA p₂, hτ, sub_self])
  -- the defect is divisible by every `u M`
  have hdiv : ∀ (f : K₁) (M : ℕ), ∃ h : K₁,
      S₁ f - S₂ (τ f) = (S₁ h - S₂ (τ h)) * S₂ (p₂.polynomialMap (u M)) := by
    intro f M
    obtain ⟨q, h, hf⟩ := exists_polynomialMap_add_pow_mul hdegA p₁ f degA.natAbs M hn
    refine ⟨h, ?_⟩
    have h1 : S₁ f = S₂ (p₂.polynomialMap q) + S₁ h * S₂ (p₂.polynomialMap (u M)) := by
      rw [hf, map_add, hS, mul_comm (p₁.polynomialMap _) h, map_mul, hS]
    have h2 : S₂ (τ f) = S₂ (p₂.polynomialMap q) + S₂ (τ h) * S₂ (p₂.polynomialMap (u M)) := by
      rw [hf, hadd, hpoly, hmul, map_add, mul_comm (p₂.polynomialMap (u M)) (τ h), map_mul]
    rw [h1, h2, sub_mul]
    abel
  refine ⟨τ, fun f => sub_eq_zero.mp (hinj ?_)⟩
  rw [map_zero]
  refine coneBulkCoefficient_separation data _ fun c mb => p₂.eq_zero_of_coefficient _ fun j k => ?_
  obtain ⟨h, hh⟩ := hdiv f (j + 1)
  have hjn : ¬ degA.natAbs * (j + 1) ≤ j := by
    have h1 : 1 ≤ degA.natAbs := Int.natAbs_pos.mpr (ne_of_lt hdegA)
    have h2 := Nat.mul_le_mul_right (j + 1) h1
    omega
  have hcoeff := coneBulkCoefficient_mul_scalar data c mb _
    ⟨_, polynomialMap_monomial_mem p₂ (degA.natAbs * (j + 1)) (2 * ((j + 1 : ℕ) : ℤ))⟩
    (ψ (S₁ h - S₂ (τ h)))
  rw [hh, map_mul, hψ]
  refine (congrArg (p₂.coefficient j k) (hcoeff.trans (mul_comm _ _))).trans ?_
  rw [coefficient_polynomialMap_monomial_mul_general hdegA p₂]
  exact ite_eq_right hjn

end HodgeAtoms
