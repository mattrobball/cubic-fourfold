module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Charpoly.Projective

public section

open Algebra.TensorProduct Polynomial
open scoped TensorProduct

namespace HodgeAtoms.Stack

universe u

/-- A semilinear shear on the tensor square forces the projective characteristic coefficients
to be invariant. -/
@[blueprint "finite_groupoid_tensor_shear_charpoly"]
theorem finite_groupoid_tensor_shear_charpoly
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.Finite A B] [Module.Projective A B]
    (t : A →+* B) (σ : B ≃+* B)
    [hσpair : RingHomInvPair (σ : B →+* B) (σ.symm : B →+* B)]
    [hσpair' : RingHomInvPair (σ.symm : B →+* B) (σ : B →+* B)]
    (hσ : ∀ a, σ (algebraMap A B a) = t a)
    (φ : B ⊗[A] B ≃ₛₗ[(σ : B →+* B)] B ⊗[A] B)
    (hφ_mul : ∀ x y, φ (x * y) = φ x * φ y)
    (hφ : ∀ a, φ ((1 : B) ⊗ₜ[A] t a) = (1 : B) ⊗ₜ[A] t a)
    (f : A) (i : ℕ) :
    (LinearMap.projectiveCharpolyRev (Algebra.lmul A B (t f))).coeff i ∈
      (algebraMap A B).eqLocus t := by
  let Q := LinearMap.projectiveCharpolyRev (Algebra.lmul A B (t f))
  have hbc : Q.map (algebraMap A B) =
      LinearMap.projectiveCharpolyRev
        (Algebra.lmul B (B ⊗[A] B) ((1 : B) ⊗ₜ[A] t f)) := by
    rw [← Algebra.baseChange_lmul, LinearMap.projectiveCharpolyRev_baseChange]
  have hshear := LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq φ
    (f := Algebra.lmul B (B ⊗[A] B) ((1 : B) ⊗ₜ[A] t f))
    (g := Algebra.lmul B (B ⊗[A] B) ((1 : B) ⊗ₜ[A] t f)) fun y ↦ by
      rw [Algebra.coe_lmul_eq_mul, LinearMap.mul_apply', LinearMap.mul_apply',
        hφ_mul, hφ]
  have hQ : Q.map (algebraMap A B) = Q.map t := by
    rw [hbc, hshear, ← hbc, Polynomial.map_map]
    congr 1
    ext a
    simp [hσ a]
  simpa [Q] using congr(AddMonoidAlgebra.coeff $hQ i)

end HodgeAtoms.Stack
