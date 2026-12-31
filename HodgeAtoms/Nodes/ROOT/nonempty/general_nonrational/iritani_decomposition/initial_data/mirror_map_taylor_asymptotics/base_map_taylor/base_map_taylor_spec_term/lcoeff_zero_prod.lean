module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic

public noncomputable section

open scoped TensorProduct

namespace HodgeAtoms

/-- Extracting the even monomial coefficient at zero from a bulk super polynomial
is multiplicative: it is the augmentation on the even polynomial factor, tensored with the
identity on the exterior factor. -/
theorem lcoeff_zero_rTensor_list_prod {R : Type*} [CommRing R] {σ M : Type*}
    [AddCommGroup M] [Module R M] (L : List (MvPolynomial σ R ⊗[R] ExteriorAlgebra R M)) :
    TensorProduct.lid R (ExteriorAlgebra R M)
        (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M)) L.prod) =
      (L.map fun x => TensorProduct.lid R (ExteriorAlgebra R M)
        (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M)) x)).prod := by
  have hF1 : TensorProduct.lid R (ExteriorAlgebra R M)
      (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M))
        (1 : MvPolynomial σ R ⊗[R] ExteriorAlgebra R M)) = 1 := by
    rw [Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul, TensorProduct.lid_tmul]
    simp [MvPolynomial.lcoeff]
  have hF : ∀ x y : MvPolynomial σ R ⊗[R] ExteriorAlgebra R M,
      TensorProduct.lid R (ExteriorAlgebra R M)
        (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M)) (x * y)) =
      TensorProduct.lid R (ExteriorAlgebra R M)
          (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M)) x) *
        TensorProduct.lid R (ExteriorAlgebra R M)
          (((MvPolynomial.lcoeff R 0).rTensor (ExteriorAlgebra R M)) y) := by
    intro x y
    induction x using TensorProduct.inductionOn with
    | tmul p a =>
      induction y using TensorProduct.inductionOn with
      | tmul p' a' =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
          LinearMap.rTensor_tmul, TensorProduct.lid_tmul, TensorProduct.lid_tmul,
          TensorProduct.lid_tmul]
        change MvPolynomial.constantCoeff (p * p') • (a * a') =
          (MvPolynomial.constantCoeff p • a) * (MvPolynomial.constantCoeff p' • a')
        rw [map_mul]
        exact (smul_mul_smul_comm _ _ _ _).symm
      | add y₁ y₂ h₁ h₂ => rw [mul_add, map_add, map_add, h₁, h₂, map_add, map_add, mul_add]
    | add x₁ x₂ h₁ h₂ => rw [add_mul, map_add, map_add, h₁, h₂, map_add, map_add, add_mul]
  induction L with
  | nil => exact hF1
  | cons x xs ih => rw [List.prod_cons, List.map_cons, List.prod_cons, hF, ih]

end HodgeAtoms
