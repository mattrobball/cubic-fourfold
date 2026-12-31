module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Tactic

public section
open scoped LaurentPolynomial
namespace HodgeAtoms.QRR

/-- Inverse-lambda evaluation negates the exponent of each coefficient. -/
theorem polyInvLambdaToLaurent_coeff (p : Polynomial ℂ) (L : ℕ) :
    (polyInvLambdaToLaurent p).coeff (-(L : ℤ)) = p.coeff L := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
  | monomial k a =>
    rw [polyInvLambdaToLaurent_def, Polynomial.aeval_monomial, LaurentPolynomial.T_pow,
      ← LaurentPolynomial.C_eq_algebraMap, LaurentPolynomial.coeff_C_mul_T,
      Polynomial.coeff_monomial, Finsupp.single_apply]
    simp

/-- A complex linear functional applied coefficientwise commutes with
right multiplication by a scalar Laurent polynomial. -/
theorem laurent_map_mul_scalar {H : Type} [Ring H] [Algebra ℂ H]
    (A : H →ₗ[ℂ] ℂ) (Y : H[T;T⁻¹]) (g : ℂ[T;T⁻¹]) :
    AddMonoidAlgebra.map A.toAddMonoidHom
      (Y * AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom g) =
    AddMonoidAlgebra.map A.toAddMonoidHom Y * g := by
  induction g using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [AddMonoidAlgebra.map_add, mul_add, AddMonoidAlgebra.map_add, hp, hq, mul_add]
  | C_mul_T n a =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.map_single]
    apply LaurentPolynomial.ext
    intro k
    rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply,
      AddMonoidAlgebra.coeff_mul_single_apply, AddMonoidAlgebra.coeff_mul_single_apply,
      AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply]
    change A (Y.coeff (k + -n) * algebraMap ℂ H a) = A (Y.coeff (k + -n)) * a
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- Cancel the rank factor against the twisted dual and undo the signed
Novikov shift, for one basis coordinate of one insertion word. -/
theorem normalized_output_coeff {H : Type} [Ring H] [Algebra ℂ H]
    (A : H →ₗ[ℂ] ℂ) (Y : H[T;T⁻¹]) (R : ℂ[T;T⁻¹]) (γ p : Polynomial ℂ)
    (hY : AddMonoidAlgebra.map A.toAddMonoidHom Y * R = polyInvLambdaToLaurent γ)
    (ρ : ℤ) (s : ℤ) (k L : ℕ) :
    (-1 : ℂ) ^ ρ * A ((((-1 : H[T;T⁻¹]) ^ k * Y) *
      AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
        (LaurentPolynomial.C (s : ℂ) * (R *
          (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
          polyInvLambdaToLaurent p))).coeff (-(L : ℤ) - ρ)) =
      (s • ((-1 : Polynomial ℂ) ^ k * (γ * p))).coeff L := by
  have hs : AddMonoidAlgebra.map A.toAddMonoidHom ((-1 : H[T;T⁻¹]) ^ k * Y) =
      (-1 : ℂ[T;T⁻¹]) ^ k * AddMonoidAlgebra.map A.toAddMonoidHom Y := by
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    split <;> simp [AddMonoidAlgebra.map_neg]
  have hprod : AddMonoidAlgebra.map A.toAddMonoidHom
      (((-1 : H[T;T⁻¹]) ^ k * Y) *
      AddMonoidAlgebra.map (algebraMap ℂ H).toAddMonoidHom
        (LaurentPolynomial.C (s : ℂ) * (R *
          (LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) * LaurentPolynomial.T (-ρ)) *
          polyInvLambdaToLaurent p))) =
      LaurentPolynomial.C ((-1 : ℂ) ^ (-ρ)) *
        polyInvLambdaToLaurent (s • ((-1 : Polynomial ℂ) ^ k * (γ * p))) *
          LaurentPolynomial.T (-ρ) := by
    rw [laurent_map_mul_scalar, hs, map_zsmul, map_mul, map_pow, map_neg, map_one, map_mul,
      ← hY, zsmul_eq_mul, map_intCast]
    ring
  have h := congrArg (fun z : ℂ[T;T⁻¹] => z.coeff (-(L : ℤ) - ρ)) hprod
  rw [AddMonoidAlgebra.coeff_map, Finsupp.mapRange_apply, LaurentPolynomial.coeff_mul_T,
    show -(L : ℤ) - ρ - -ρ = -(L : ℤ) by omega, LaurentPolynomial.coeff_C_mul,
    polyInvLambdaToLaurent_coeff] at h
  refine (congrArg (fun z : ℂ => (-1 : ℂ) ^ ρ * z) h).trans ?_
  rw [← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), add_neg_cancel, zpow_zero, one_mul]

end HodgeAtoms.QRR
