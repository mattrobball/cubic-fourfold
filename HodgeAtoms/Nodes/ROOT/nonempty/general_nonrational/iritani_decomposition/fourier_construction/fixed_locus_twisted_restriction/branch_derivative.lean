module

public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.Algebra.TrivSqZeroExt.Basic

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- The mixed derivative tensor transforms by the smoothing multiplier,
also when the two axes are exchanged. -/
theorem bigJFixed_mixedDerivative {R : Type*} [CommRing R]
    {L M : Type*} [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
    (x y : L) (z w : M) (a b c d : R) (hac : a*c = 0) (hbd : b*d = 0) :
    (a • x + b • y) ⊗ₜ[R] (c • z + d • w) + (c • x + d • y) ⊗ₜ[R] (a • z + b • w) =
      (a*d+b*c) • (x ⊗ₜ[R] w + y ⊗ₜ[R] z) := by
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_smul, mul_comm c a, mul_comm d b, mul_comm c b,
    mul_comm d a, hac, hbd, zero_smul, TensorProduct.zero_tmul, zero_add, add_zero, add_smul, smul_add]
  simp only [add_assoc,add_left_comm,add_comm]

/-- The linear coordinates of any square-zero lift along the node
transform by the coefficients evaluated at the section. -/
theorem bigJFixed_branchDerivative {R B L : Type*} [CommRing R] [CommRing B]
    [AddCommGroup L] [Module R L] [Module Rᵐᵒᵖ L] [IsCentralScalar R L]
    (ρ : B →+* TrivSqZeroExt R L) (σ : B →+* R)
    (h : ∀ z, (ρ z).fst = σ z) (x y a b : B) (hx : σ x = 0) (hy : σ y = 0) :
    (ρ (a*x+b*y)).snd = σ a • (ρ x).snd + σ b • (ρ y).snd := by
  rw [map_add,map_mul,map_mul,TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_mul,
    TrivSqZeroExt.snd_mul,h,h,h,h,hx,hy]
  simp

/-- The mixed tensor of two first-order branch lifts on an overlap scales
by the value of the smoothing transition at the marked point. -/
theorem bigJFixed_branchChange {R B L M : Type*} [CommRing R] [CommRing B]
    [AddCommGroup L] [Module R L] [Module Rᵐᵒᵖ L] [IsCentralScalar R L]
    [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
    (ρ : B →+* TrivSqZeroExt R L) (τ : B →+* TrivSqZeroExt R M) (σ : B →+* R)
    (hρ : ∀ z, (ρ z).fst = σ z) (hτ : ∀ z, (τ z).fst = σ z)
    (x y a b c d : B) (hx : σ x = 0) (hy : σ y = 0)
    (hac : σ (a*c) = 0) (hbd : σ (b*d) = 0) :
    (ρ (a*x+b*y)).snd ⊗ₜ[R] (τ (c*x+d*y)).snd +
      (ρ (c*x+d*y)).snd ⊗ₜ[R] (τ (a*x+b*y)).snd =
      σ (a*d+b*c) • ((ρ x).snd ⊗ₜ[R] (τ y).snd + (ρ y).snd ⊗ₜ[R] (τ x).snd) := by
  rw [bigJFixed_branchDerivative ρ σ hρ x y a b hx hy,
    bigJFixed_branchDerivative τ σ hτ x y c d hx hy,
    bigJFixed_branchDerivative ρ σ hρ x y c d hx hy,
    bigJFixed_branchDerivative τ σ hτ x y a b hx hy, map_add,map_mul,map_mul]
  rw [map_mul] at hac hbd
  exact bigJFixed_mixedDerivative _ _ _ _ _ _ _ _ hac hbd
end HodgeAtoms
