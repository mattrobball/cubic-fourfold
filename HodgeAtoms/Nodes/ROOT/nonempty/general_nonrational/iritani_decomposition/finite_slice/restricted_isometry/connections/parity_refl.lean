module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.bulk_divisor_coefficients.pullback_base_parity

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- On a presented Laurent cone-and-bulk completion carrying an actual cone-bulk structure, the
parity involution of any Laurent cone-bulk operator family acts by the sign of the parity grading
on every homogeneous element. -/
theorem LaurentConeBulkOperators.parity_eq_sign_refl
    (degA : ℤ) (hdegA : degA < 0)
    (laur : LaurentGradedCompletionData ℂ 2 degA)
    {C : Type} [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1
      laur.2.2.2.1 C inferInstance degC wt d),
    let A := coneBulkCompletedAlgebra data
    ∀ (τ : TopologicalSpace A) (z a : A) (Q : C → A)
      (b : {k : ℕ // 0 < k} → A)
      (hcoords : LaurentConeBulkCoordinatesOn degA laur C degC wt d data A τ z a Q b)
      (ops : LaurentConeBulkOperators A C d z a Q b)
      (grading : ℤ × ZMod 2 → Submodule ℂ A)
      (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (hstruct : IsActualConeBulkStructure data (AlgEquiv.refl (R := ℂ) (A₁ := ↥A))
        grading 𝒜 F),
      ∀ (q : ZMod 2) (x : A), x ∈ 𝒜 q →
        ops.parity x = (-1 : ℤ) ^ q.val • x := by
  intro data A τ z a Q b hcoords ops grading 𝒜 F hstruct
  exact LaurentConeBulkOperators.parity_eq_sign_of_mem degA hdegA laur degC wt data A τ z a Q b
    hcoords ops rfl grading 𝒜 F hstruct

end HodgeAtoms
