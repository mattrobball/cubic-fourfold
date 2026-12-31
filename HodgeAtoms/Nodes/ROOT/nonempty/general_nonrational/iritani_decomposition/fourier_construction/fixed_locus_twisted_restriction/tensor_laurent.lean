module

public import TauCeti.Algebra.Polynomial.Laurent.TensorProduct
public import Mathlib.Analysis.Complex.Basic

public section

open scoped TensorProduct
open LaurentPolynomial
namespace HodgeAtoms

/-- The coefficient equivalence also respects the ordered cup product. -/
theorem bigJFixed_tensor_laurent (A : Type*) [Semiring A] [Algebra ℂ A] :
    ∃ e : (LaurentPolynomial ℂ ⊗[ℂ] A) ≃+* LaurentPolynomial A,
      (∀ x, (e x).coeff = TauCeti.laurentTensorCoeff ℂ A x) ∧
      (∀ n a, e (T n ⊗ₜ[ℂ] a) = C a * T n) := by
  let f : LaurentPolynomial A ≃ₗ[ℂ] (LaurentPolynomial ℂ ⊗[ℂ] A) :=
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).trans (TauCeti.laurentTensorCoeff ℂ A).symm
  have hf (n : ℤ) (a : A) : f (C a * T n) = T n ⊗ₜ[ℂ] a := by
    rw [← single_eq_C_mul_T]
    exact TauCeti.laurentTensorCoeff_symm_single n a
  have hm (x y : LaurentPolynomial A) : f (x*y) = f x * f y := by
    induction x using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
    | C_mul_T m a =>
      induction y using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
      | C_mul_T n b =>
        rw [(commute_T m (C b)).mul_mul_mul_comm, ← map_mul, ← T_add,
          hf, hf, hf, Algebra.TensorProduct.tmul_mul_tmul, ← T_add]
  let g : LaurentPolynomial A ≃+* (LaurentPolynomial ℂ ⊗[ℂ] A) :=
    { f.toAddEquiv with map_mul' := hm }
  exact ⟨g.symm, fun _ => rfl, fun n a => g.symm_apply_eq.mpr (hf n a).symm⟩

end HodgeAtoms
