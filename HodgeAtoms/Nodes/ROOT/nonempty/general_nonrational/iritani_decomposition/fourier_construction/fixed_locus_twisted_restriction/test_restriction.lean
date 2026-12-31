module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- A linear test of all Laurent coordinates is the evaluation of the
polynomial obtained by applying the test coefficient by coefficient. -/
theorem bigJFixed_test_restriction {R H : Type} [Ring R] [Algebra ℂ R] [Ring H] [Algebra ℂ H]
    (a : LaurentPolynomial ℂ →ₐ[ℂ] R) (s : R) (L : Module.Dual ℂ H)
    (p : Polynomial H) (q : Polynomial ℂ) (hq : ∀ j, q.coeff j = L (p.coeff j)) :
    ((TensorProduct.rid ℂ R).toLinearMap.comp (L.lTensor R))
      (∑ᶠ l : ℤ, (s * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l) =
      s * a (Polynomial.toLaurent q) := by
  classical
  have hsub : q.support ⊆ p.support := by
    intro i hi
    simp only [Polynomial.mem_support_iff, hq] at hi ⊢
    exact fun h => hi (by rw [h, map_zero])
  have hex : q = ∑ i ∈ p.support, Polynomial.monomial i (q.coeff i) := by
    refine q.as_sum_support.trans (Finset.sum_subset hsub ?_)
    intro i _ hi
    rw [Polynomial.notMem_support_iff.mp hi, map_zero]
  rw [finsum_eq_sum_of_support_subset _ (s := (Polynomial.toLaurent p).coeff.support) ?_]
  · conv_rhs => rw [hex]
    rw [LaurentPolynomial.support_coeff_toLaurent, Finset.sum_map, map_sum, map_sum, map_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change ((TensorProduct.rid ℂ R).toLinearMap.comp (L.lTensor R))
      ((s * a (LaurentPolynomial.T (j : ℤ))) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff (j : ℤ)) = _
    rw [LaurentPolynomial.coeff_toLaurent_natCast, Polynomial.toLaurent_C_mul_T,
      ← LaurentPolynomial.smul_eq_C_mul, map_smul, mul_smul_comm, hq]
    simp
  · intro l hl
    exact Finsupp.mem_support_iff.mpr (fun h => hl (by simp only [h, TensorProduct.tmul_zero]))

end HodgeAtoms
