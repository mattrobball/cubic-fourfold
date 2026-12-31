module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_three
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tensor_laurent
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_class_compare
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_dual_coeff
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.Polynomial.Degree.Support

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct
namespace HodgeAtoms
open QRR LaurentPolynomial

variable (F : SmoothProjectiveComplexVariety) {W : Finset ℤ} (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf F.scheme)

include hW in
theorem bigJFixed_euler_central (y : LaurentPolynomial (CohomologyRing F)) :
    gradedBundleEquivariantEulerClass F W V * y = y * gradedBundleEquivariantEulerClass F W V := by
  obtain ⟨e,he,hm⟩ := bigJFixed_tensor_laurent (CohomologyRing F)
  have hE : e (equivariantEulerClass F hW V) = gradedBundleEquivariantEulerClass F W V := by
    apply LaurentPolynomial.ext
    intro l
    rw [he, laurentTensorCoeff_equivariantEulerClass]
  induction y using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, add_mul, hp, hq]
  | C_mul_T n a =>
    have hc : gradedBundleEquivariantEulerClass F W V * C a =
        C a * gradedBundleEquivariantEulerClass F W V := by
      have ha := hm 0 a
      rw [T_zero, T_zero, mul_one] at ha
      conv_lhs => rw [← hE, ← ha, ← map_mul]
      apply LaurentPolynomial.ext
      intro l
      rw [he, laurentTensorCoeff_equivariantEulerClass_mul]
    rw [← mul_assoc, hc, mul_assoc, mul_assoc, T_mul n (gradedBundleEquivariantEulerClass F W V)]

theorem bigJFixed_laurent_trace {A : Type*} [Semiring A] [Algebra ℂ A]
    (J : A →ₗ[ℂ] ℂ) (inv : LaurentPolynomial A)
    (f : A → LaurentPolynomial ℂ) (hf : ∀ a l, (f a).coeff l = J (a * inv.coeff l))
    (p : Polynomial A) (l : ℤ) :
    (∑ i ∈ p.support, T (i : ℤ) * f (p.coeff i)).coeff l =
      J ((p.toLaurent * inv).coeff l) := by
  conv_rhs => rw [Polynomial.as_sum_support_C_mul_X_pow p, map_sum, Finset.sum_mul]
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.toLaurent_C_mul_X_pow, mul_assoc, T_mul, T_mul, coeff_mul_T, hf,
    coeff_C_mul, coeff_mul_T]

/-- Evaluate polynomial tests using the primary three-point vertex, with the
inverse Euler factor placed between the two arguments in the pairing. -/
theorem bigJFixed_support_trace :
    ∃ inv : LaurentPolynomial (CohomologyRing F),
      inv * gradedBundleEquivariantEulerClass F W V = 1 ∧
      ∀ (x y : Polynomial (CohomologyRing F)) (l : ℤ),
        (∑ i ∈ (x*y).support, T (i : ℤ) *
          eulerNormalizationTwistedCorrelator F hW V 3 0 ![(x*y).coeff i,1,1] 0).coeff l =
          cohomologyForm F ((x.toLaurent * inv * y.toLaurent).coeff l) := by
  obtain ⟨inv,hi,ht⟩ := bigJFixed_inverse_trace F hW V
  refine ⟨inv,hi,fun x y l => ?_⟩
  have hc : y.toLaurent * inv = inv * y.toLaurent := by
    let e := gradedBundleEquivariantEulerClass F W V
    have h : e * inv = 1 := (bigJFixed_euler_central F hW V inv).trans hi
    calc
      _ = inv * e * (y.toLaurent * inv) := by rw [hi, one_mul]
      _ = inv * y.toLaurent := by
        rw [mul_assoc, ← mul_assoc e, bigJFixed_euler_central F hW V, mul_assoc _ e, h, mul_one]
  refine (bigJFixed_laurent_trace (cohomologyForm F) inv
    (fun z => eulerNormalizationTwistedCorrelator F hW V 3 0 ![z,1,1] 0)
    (fun a k => by simpa using ht ![a,1,1] k) (x*y) l).trans ?_
  rw [map_mul, mul_assoc, hc, mul_assoc]

end HodgeAtoms
