module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.numeric_matrix
import Mathlib.Tactic.Ring

public section

open scoped BigOperators

namespace HodgeAtoms.QRR

variable {H : Type*} [Ring H] [Algebra ℂ H] {I : Type*} (φ : Module.Basis I ℂ H)

theorem coeff_eval_lambdaConst (a s y : ℂ) (r p i : ℕ) :
    ((lambdaConst a p * Polynomial.X ^ r * algebraMap ℂ (Polynomial (Polynomial ℂ)) s).eval
      (Polynomial.C y)).coeff i = if p = i then a * y ^ r * s else 0 := by
  have h : (Polynomial.monomial p a : Polynomial ℂ) * Polynomial.C (y ^ r) *
      Polynomial.monomial 0 s = Polynomial.monomial p (a * y ^ r * s) := by
    rw [← Polynomial.monomial_zero_left, Polynomial.monomial_mul_monomial,
      Polynomial.monomial_mul_monomial, add_zero, add_zero]
  rw [algebraMap_eq_lambdaConst, lambdaConst_def, lambdaConst_def, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← Polynomial.C_pow, h, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- The matrix of the classes `exp (-u T) φ^e` at `u = y` is that of the polynomial class
`c = exp (-y T)`. -/
theorem dualOutput_eval (φd : I → H) (D : ℕ) (T c : Polynomial H)
    (hTD : ∀ r i, D < i → (T ^ r).coeff i = 0) (y : ℂ)
    (hc : ∀ i, c.coeff i = ∑ r ∈ Finset.range (D + 1),
      ((-1) ^ r * (r.factorial : ℂ)⁻¹ * y ^ r) • (T ^ r).coeff i) (b e : I) :
    (dualOutput φ φd D T b e).eval (Polynomial.C y) =
      ∑ j ∈ Finset.range (c.natDegree + 1), Polynomial.monomial j (φ.repr (c.coeff j * φd e) b) := by
  have hL : ∀ i, (∑ j ∈ Finset.range (c.natDegree + 1),
      Polynomial.monomial j (φ.repr (c.coeff j * φd e) b)).coeff i =
        φ.repr (c.coeff i * φd e) b := by
    intro i
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · have h1 : c.natDegree < i := by
        rw [Finset.mem_range] at h
        omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt h1, zero_mul, map_zero, Finsupp.zero_apply]
  ext i
  rw [hL, dualOutput_def, Polynomial.eval_finsetSum, Polynomial.finsetSum_coeff, Finset.sum_product,
    hc, Finset.sum_mul, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [coeff_eval_lambdaConst]
  rw [Finset.sum_ite_eq', smul_mul_assoc, map_smul, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with h
  · rfl
  · have h1 : D < i := by
      rw [Finset.mem_range] at h
      omega
    rw [hTD r i h1, zero_mul, map_zero, Finsupp.zero_apply, mul_zero]

end HodgeAtoms.QRR
