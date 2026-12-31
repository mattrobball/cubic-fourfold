module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.RingTheory.TensorProduct.Basic

public section

namespace HodgeAtoms

open scoped TensorProduct

@[blueprint "polynomial_tensor_euler"]
noncomputable def polynomialTensorEuler
    (R : Type*) [CommRing R]
    (A : Type*) [Ring A] [Algebra R A]
    (B : Type*) [Ring B] [Algebra R B] :
    TensorProduct R (TensorProduct R (Polynomial R) A) B →ₗ[R]
      TensorProduct R (TensorProduct R (Polynomial R) A) B :=
  ((Polynomial.mkDerivation R (Polynomial.X : Polynomial R) :
      Polynomial R →ₗ[R] Polynomial R).rTensor A).rTensor B

@[blueprint "HodgeAtoms.polynomialTensorEuler_apply"]
theorem polynomialTensorEuler_apply
    (R : Type*) [CommRing R]
    (A : Type*) [Ring A] [Algebra R A]
    (B : Type*) [Ring B] [Algebra R B]
    (p : Polynomial R) (a : A) (b : B) :
    polynomialTensorEuler R A B ((p ⊗ₜ[R] a) ⊗ₜ[R] b) =
      ((Polynomial.mkDerivation R (Polynomial.X : Polynomial R) p ⊗ₜ[R] a) ⊗ₜ[R] b) := by
  rfl

@[blueprint "HodgeAtoms.polynomialTensorEuler_leibniz"]
theorem polynomialTensorEuler_leibniz
    (R : Type*) [CommRing R]
    (A : Type*) [Ring A] [Algebra R A]
    (B : Type*) [Ring B] [Algebra R B]
    (x y : TensorProduct R (TensorProduct R (Polynomial R) A) B) :
    polynomialTensorEuler R A B (x * y) =
      polynomialTensorEuler R A B x * y +
      x * polynomialTensorEuler R A B y := by
  let AB := TensorProduct R (Polynomial R) A
  let P := TensorProduct R AB B
  let D : Derivation R (Polynomial R) (Polynomial R) :=
    Polynomial.mkDerivation R Polynomial.X
  letI : Ring AB := Algebra.TensorProduct.instRing
  letI : Algebra R AB := Algebra.TensorProduct.instAlgebra
  letI : Ring P := Algebra.TensorProduct.instRing
  letI : Algebra R P := Algebra.TensorProduct.instAlgebra
  change polynomialTensorEuler R A B (x * y) = _
  induction x using TensorProduct.inductionOn with
  | tmul ab₁ b₁ =>
      induction y using TensorProduct.inductionOn with
      | tmul ab₂ b₂ =>
          induction ab₁ using TensorProduct.inductionOn with
          | tmul p₁ a₁ =>
              induction ab₂ using TensorProduct.inductionOn with
              | tmul p₂ a₂ =>
                  rw [Algebra.TensorProduct.tmul_mul_tmul]
                  rw [Algebra.TensorProduct.tmul_mul_tmul]
                  change
                    ((D (p₁ * p₂) ⊗ₜ[R] (a₁ * a₂)) ⊗ₜ[R] (b₁ * b₂)) =
                      (((D p₁ ⊗ₜ[R] a₁) ⊗ₜ[R] b₁) *
                          ((p₂ ⊗ₜ[R] a₂) ⊗ₜ[R] b₂) +
                        ((p₁ ⊗ₜ[R] a₁) ⊗ₜ[R] b₁) *
                          ((D p₂ ⊗ₜ[R] a₂) ⊗ₜ[R] b₂))
                  simp only [D.leibniz, Algebra.TensorProduct.tmul_mul_tmul,
                    TensorProduct.add_tmul]
                  simp [smul_eq_mul, mul_comm]
                  exact add_comm _ _
              | add ab₂ ab₂' ih₂ ih₂' =>
                  rw [TensorProduct.add_tmul, mul_add, map_add, ih₂, ih₂',
                    map_add, mul_add, mul_add]
                  abel
          | add ab₁ ab₁' ih₁ ih₁' =>
              rw [TensorProduct.add_tmul, add_mul, map_add, ih₁, ih₁',
                map_add, add_mul, add_mul]
              abel
      | add y₁ y₂ ih₁ ih₂ =>
          rw [mul_add, map_add, ih₁, ih₂, map_add
            (polynomialTensorEuler R A B)]
          rw [mul_add, mul_add]
          abel
  | add x₁ x₂ ih₁ ih₂ =>
      rw [add_mul, map_add, ih₁, ih₂, map_add
        (polynomialTensorEuler R A B)]
      rw [add_mul, add_mul]
      abel

end HodgeAtoms
