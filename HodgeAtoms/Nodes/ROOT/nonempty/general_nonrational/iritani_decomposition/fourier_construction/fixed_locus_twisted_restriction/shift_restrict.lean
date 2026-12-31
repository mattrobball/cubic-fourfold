module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public section
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- Multiplication by a Laurent monomial commutes with the finite coefficient
expansion of a restricted basis class. -/
theorem bigJFixed_shift_restrict {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (n : ℕ) (s : EulerStage ω degx pos n) (k : ℤ) (p : Polynomial H) :
    let a := laurentToEulerStage ω degx pos n
    (LinearMap.mulRight ℂ (a (LaurentPolynomial.T k))).rTensor H
      (∑ᶠ l : ℤ, (s * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l) =
      ∑ᶠ l : ℤ, (s * a (LaurentPolynomial.T k) * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent p).coeff l := by
  classical
  intro a
  have expand (r : EulerStage ω degx pos n) :
      (∑ᶠ l : ℤ, (r * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l) =
      ∑ l ∈ (Polynomial.toLaurent p).coeff.support,
        (r * a (LaurentPolynomial.T l)) ⊗ₜ[ℂ] (Polynomial.toLaurent p).coeff l := by
    refine finsum_eq_sum_of_support_subset _ ?_
    intro l hl
    exact Finsupp.mem_support_iff.mpr (fun h => hl (by simp only [h, TensorProduct.tmul_zero]))
  rw [expand, expand, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_assoc, mul_assoc,
    ← map_mul, ← map_mul, mul_comm (LaurentPolynomial.T l)]

end HodgeAtoms
