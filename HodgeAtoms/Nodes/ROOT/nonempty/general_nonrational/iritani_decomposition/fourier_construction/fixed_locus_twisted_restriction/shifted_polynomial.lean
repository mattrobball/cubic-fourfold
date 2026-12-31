module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_trace

public section

namespace HodgeAtoms

/-- Complementary traces of the unshifted value suffice for every nonnegative
shift of a coefficientwise integration polynomial. -/
theorem bigJFixed_shifted_polynomial {R : Type} [Semiring R] (P : Polynomial R)
    (f : R → ℂ) (hf : f 0 = 0) (s : ℕ)
    (tr : borelStageFamily PUnit.{1} s (2*s) →ₗ[ℂ] ℂ) (hinj : Function.Injective tr)
    (x : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ) :
    let l := borelStageRestriction PUnit.{1} s (borelLambda PUnit ℂ)
    (∀ i ≤ s, tr ((l ^ i * x) (2*s)) = f (P.coeff (s-i)) * tr ((l ^ s) (2*s))) →
    ∀ t : ℕ, bigJFixed_shifted_test s t
      (∑ i ∈ P.support, LaurentPolynomial.T (i : ℤ) *
        algebraMap ℂ (LaurentPolynomial ℂ) (f (P.coeff i))) x := by
  classical
  intro l h t
  let p : Polynomial ℂ := ∑ i ∈ P.support, Polynomial.C (f (P.coeff i)) * Polynomial.X ^ i
  have hc (j : ℕ) : p.coeff j = f (P.coeff j) := by
    unfold p
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq]
    split
    · rfl
    · rename_i hj
      rw [Polynomial.notMem_support_iff.mp hj, hf]
  have hx := (bigJFixed_polynomial_trace s tr hinj x p).mpr
    (fun i hi => by rw [hc]; exact h i hi)
  have hp : p.toLaurent = ∑ i ∈ P.support, LaurentPolynomial.T (i : ℤ) *
      algebraMap ℂ (LaurentPolynomial ℂ) (f (P.coeff i)) := by
    unfold p
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.toLaurent_C_mul_X_pow]
    exact mul_comm _ _
  rw [bigJFixed_shifted_test_eq]
  rw [← hp, ← Polynomial.toLaurent_X_pow, ← map_mul, Polynomial.trunc_toLaurent,
    map_mul, borelStageRestriction_mul, hx]

end HodgeAtoms
