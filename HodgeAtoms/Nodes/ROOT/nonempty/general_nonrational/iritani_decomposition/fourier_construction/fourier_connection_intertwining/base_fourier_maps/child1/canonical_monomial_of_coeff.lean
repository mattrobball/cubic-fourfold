module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fourier_connection_intertwining.base_fourier_maps.child1.curve_monomial_image.monomial_coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.monomial_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.existence.parameter.curve_term_finiteness
import Mathlib.RingTheory.TensorProduct.Basic

public section

open scoped TensorProduct Classical
open HodgeAtoms.BlowupCoefficientRings

namespace HodgeAtoms

set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Pos" => {a : ℕ // 0 < a}
local notation "BulkIdx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})

/-- If an element `x` of an algebra `A` equipped with an actual cone-bulk structure over a graded
Laurent completion has scalar Laurent coefficients equal to `1` at `(q, (0, ∅), 0, n)` and `0`
everywhere else, then `x` lies in `grading (n * du + degM q, 0)` and lies in every filtration
ideal `F m` with `m + 1 ≤ wt q`. -/
theorem coneBulk_mem_grading_and_filtration_of_laurentCoefficient
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : Pos → ℕ} :
    letI : CommRing laur.carrier := laur.commRing
    letI : Algebra ℂ laur.carrier := laur.algebra
    ∀ (data : ConeBulkCompletionData ℂ laur.carrier laur.grading M degM wt d)
      {A : Type} [Ring A] [Algebra ℂ A]
      (e : A ≃ₐ[ℂ] coneBulkCompletedAlgebra data)
      (grading : ℤ × ZMod 2 → Submodule ℂ A)
      (parity : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A),
      IsActualConeBulkStructure data e grading parity F →
      ∀ (x : A) (q : M) (n : ℤ),
        (∀ (b : M) (nu : BulkIdx[d]) (z : ℕ) (k : ℤ),
          laur.presentation.coefficient z k (coneBulkCoefficient data b nu (e x)) =
            if b = q ∧ nu = (0, ∅) ∧ z = 0 ∧ k = n then (1 : ℂ) else 0) →
        x ∈ grading (n * du + degM q, 0) ∧
          ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ≤ wt q → x ∈ F m := by
  classical
  let : CommRing laur.carrier := laur.commRing
  let : Algebra ℂ laur.carrier := laur.algebra
  let : Ring (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) := Algebra.TensorProduct.instAlgebra
  let : Ring (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)) := Algebra.TensorProduct.instRing
  let : Algebra ℂ (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
      ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ)) := Algebra.TensorProduct.instAlgebra
  let : Ring ((laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ))) := Algebra.TensorProduct.instRing
  let : Algebra ℂ ((laur.carrier ⊗[ℂ] AddMonoidAlgebra ℂ M) ⊗[ℂ]
      (MvPolynomial {a : Pos // Even (d a)} ℂ ⊗[ℂ]
        ExteriorAlgebra ℂ ({a : Pos // Odd (d a)} →₀ ℂ))) := Algebra.TensorProduct.instAlgebra
  intro data A _ _ e grading parity F hG x q n hx
  have hxeq : x = e.symm (degreewiseCompletionCanonicalMap data.quotData
      ((laur.presentation.polynomialMap (LaurentPolynomial.T n) ⊗ₜ[ℂ]
        AddMonoidAlgebra.single q (1 : ℂ)) ⊗ₜ[ℂ] 1)) := by
    refine e.injective ?_
    rw [AlgEquiv.apply_symm_apply]
    refine coneBulk_eq_of_laurentCoefficient laur data _ _ fun b nu z k => ?_
    rw [hx b nu z k, monomial_coefficient laur degM wt d data q b n nu z k]
    have hiff : (b = q ∧ nu = (0, ∅) ∧ z = 0 ∧ k = n) ↔
        ((0, ∅) = nu ∧ q = b ∧ z = 0 ∧ k = n) := by
      constructor
      · rintro ⟨hb, hnu, hz, hk⟩; exact ⟨hnu.symm, hb.symm, hz, hk⟩
      · rintro ⟨hnu, hb, hz, hk⟩; exact ⟨hb.symm, hnu.symm, hz, hk⟩
    by_cases hcond : b = q ∧ nu = (0, ∅) ∧ z = 0 ∧ k = n
    · rw [ite_eq_left hcond, ite_eq_left (hiff.mp hcond)]
    · rw [ite_eq_right hcond, ite_eq_right (mt hiff.mpr hcond)]
  rw [hxeq]
  exact ⟨canonicalMonomial_mem_grading data e grading parity F hG
      (laur.presentation.polynomialMap (LaurentPolynomial.T n)) (n * du)
      (laurentT_mem_grading laur n) q,
    fun m hm => canonicalMonomial_mem_filtration data e grading parity F hG
      (laur.presentation.polynomialMap (LaurentPolynomial.T n)) (n * du)
      (laurentT_mem_grading laur n) q m hm⟩

end HodgeAtoms
