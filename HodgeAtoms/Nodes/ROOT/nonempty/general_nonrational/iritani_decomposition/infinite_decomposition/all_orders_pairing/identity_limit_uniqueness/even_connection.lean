module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.TensorProduct.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.horizontal_summands
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.identity_limit_uniqueness.sum_connection

public section

open scoped TensorProduct

namespace HodgeAtoms

variable {R A V ι : Type*} [CommRing R] [Ring A] [Algebra R A] [AddCommGroup V] [Module R V]
  [Fintype ι]

/-- The connection `z D + (κ + D u) ⋆` of a pulled-back quantum connection is additive, satisfies
the Leibniz rule on multiples of basis vectors, and is `(κ + D u) ⋆` on the basis, when the product
with `κ + D u` is linear over the coefficients in the other factor. -/
theorem exists_even_connection (φ : Module.Basis ι R V) (z : A) (D : A →ₗ[R] A) (hD : D 1 = 0)
    (star : (A ⊗[R] V) →+ (A ⊗[R] V) →+ (A ⊗[R] V)) (κ : ι → R) (u : ι → A)
    (hlin : ∀ (a : A) (y : A ⊗[R] V),
      star (∑ l, (algebraMap R A (κ l) + D (u l)) ⊗ₜ[R] φ l) (a • y) =
        a • star (∑ l, (algebraMap R A (κ l) + D (u l)) ⊗ₜ[R] φ l) y) :
    ∃ T : (A ⊗[R] V) →+ (A ⊗[R] V),
      (∀ y, T y = (TensorProduct.comm R A V).symm
        ((LinearMap.lTensor V (LinearMap.mulLeft R z ∘ₗ D)) (TensorProduct.comm R A V y) +
          (TensorProduct.comm R V A).symm
            (star (TensorProduct.comm R V A ((∑ l, κ l • φ l) ⊗ₜ[R] (1 : A) +
              (LinearMap.lTensor V D) (∑ l, φ l ⊗ₜ[R] u l)))
              (TensorProduct.comm R V A (TensorProduct.comm R A V y))))) ∧
      (∀ (a : A) (q : ι), T (a • Algebra.TensorProduct.basis A φ q) =
        (z * D a) • Algebra.TensorProduct.basis A φ q +
          a • T (Algebra.TensorProduct.basis A φ q)) ∧
      ∀ q, T (Algebra.TensorProduct.basis A φ q) =
        star ((1 : A) ⊗ₜ[R] (∑ l, κ l • φ l) + ∑ l, D (u l) ⊗ₜ[R] φ l) ((1 : A) ⊗ₜ[R] φ q) := by
  have hv1 : TensorProduct.comm R V A ((∑ l, κ l • φ l) ⊗ₜ[R] (1 : A) +
      (LinearMap.lTensor V D) (∑ l, φ l ⊗ₜ[R] u l)) =
        (1 : A) ⊗ₜ[R] (∑ l, κ l • φ l) + ∑ l, D (u l) ⊗ₜ[R] φ l := by
    simp only [map_add, map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
  have hv2 : ∑ l, (algebraMap R A (κ l) + D (u l)) ⊗ₜ[R] φ l =
      (1 : A) ⊗ₜ[R] (∑ l, κ l • φ l) + ∑ l, D (u l) ⊗ₜ[R] φ l := by
    simp only [TensorProduct.add_tmul, Finset.sum_add_distrib, TensorProduct.tmul_sum,
      Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
  rw [hv2] at hlin
  let T : (A ⊗[R] V) →+ (A ⊗[R] V) :=
    ((TensorProduct.comm R A V).symm.toLinearMap ∘ₗ
      (LinearMap.lTensor V (LinearMap.mulLeft R z ∘ₗ D)) ∘ₗ
        (TensorProduct.comm R A V).toLinearMap).toAddMonoidHom +
      star ((1 : A) ⊗ₜ[R] (∑ l, κ l • φ l) + ∑ l, D (u l) ⊗ₜ[R] φ l)
  have hT : ∀ (a : A) (x : V), T (a ⊗ₜ[R] x) = (z * D a) ⊗ₜ[R] x +
      star ((1 : A) ⊗ₜ[R] (∑ l, κ l • φ l) + ∑ l, D (u l) ⊗ₜ[R] φ l) (a ⊗ₜ[R] x) :=
    fun _ _ => rfl
  refine ⟨T, fun y => ?_, connection_operator_leibniz φ z D hD star _ hlin T hT, fun q => ?_⟩
  · rw [hv1]
    induction y with
    | tmul a x => rw [connection_operator_tmul, hT]
    | add y y' hy hy' =>
      rw [map_add, hy, hy']
      simp only [map_add]
      abel
  · rw [Algebra.TensorProduct.basis_apply, hT, hD, mul_zero, TensorProduct.zero_tmul, zero_add]

/-- The multiple `b (z D + (D u) ⋆)` of a pulled-back quantum connection is additive, satisfies the
Leibniz rule for `b D` on multiples of basis vectors, and is `(b D u) ⋆` on the basis, when `b`
commutes with `z` and the product with `b D u` is linear over the coefficients in the other
factor. -/
theorem exists_even_multiple_connection (φ : Module.Basis ι R V) (z b : A) (hbz : b * z = z * b)
    (D : A →ₗ[R] A) (hD : D 1 = 0) (star : (A ⊗[R] V) →+ (A ⊗[R] V) →+ (A ⊗[R] V))
    (hleft : ∀ x y, star (b • x) y = b • star x y) (u : ι → A)
    (hlin : ∀ (a : A) (y : A ⊗[R] V), star (∑ l, (b * D (u l)) ⊗ₜ[R] φ l) (a • y) =
      a • star (∑ l, (b * D (u l)) ⊗ₜ[R] φ l) y) :
    ∃ T : (A ⊗[R] V) →+ (A ⊗[R] V),
      (∀ y, T y = b • (TensorProduct.comm R A V).symm
        ((LinearMap.lTensor V (LinearMap.mulLeft R z ∘ₗ D)) (TensorProduct.comm R A V y) +
          (TensorProduct.comm R V A).symm
            (star (TensorProduct.comm R V A ((LinearMap.lTensor V D) (∑ l, φ l ⊗ₜ[R] u l)))
              (TensorProduct.comm R V A (TensorProduct.comm R A V y))))) ∧
      (∀ (a : A) (q : ι), T (a • Algebra.TensorProduct.basis A φ q) =
        (z * (b * D a)) • Algebra.TensorProduct.basis A φ q +
          a • T (Algebra.TensorProduct.basis A φ q)) ∧
      ∀ q, T (Algebra.TensorProduct.basis A φ q) =
        star (∑ l, (b * D (u l)) ⊗ₜ[R] φ l) ((1 : A) ⊗ₜ[R] φ q) := by
  have hv1 : TensorProduct.comm R V A ((LinearMap.lTensor V D) (∑ l, φ l ⊗ₜ[R] u l)) =
      ∑ l, D (u l) ⊗ₜ[R] φ l := by
    simp only [map_sum, LinearMap.lTensor_tmul, TensorProduct.comm_tmul]
  have hv2 : ∑ l, (b * D (u l)) ⊗ₜ[R] φ l = b • ∑ l, D (u l) ⊗ₜ[R] φ l := by
    simp only [Finset.smul_sum, TensorProduct.smul_tmul', smul_eq_mul]
  let D' : A →ₗ[R] A := LinearMap.mulLeft R b ∘ₗ D
  have hD' : D' 1 = 0 := by
    change b * D 1 = 0
    rw [hD, mul_zero]
  let T : (A ⊗[R] V) →+ (A ⊗[R] V) :=
    ((TensorProduct.comm R A V).symm.toLinearMap ∘ₗ
      (LinearMap.lTensor V (LinearMap.mulLeft R z ∘ₗ D')) ∘ₗ
        (TensorProduct.comm R A V).toLinearMap).toAddMonoidHom +
      star (∑ l, (b * D (u l)) ⊗ₜ[R] φ l)
  have hT : ∀ (a : A) (x : V), T (a ⊗ₜ[R] x) = (z * D' a) ⊗ₜ[R] x +
      star (∑ l, (b * D (u l)) ⊗ₜ[R] φ l) (a ⊗ₜ[R] x) := fun _ _ => rfl
  refine ⟨T, fun y => ?_, connection_operator_leibniz φ z D' hD' star _ hlin T hT, fun q => ?_⟩
  · rw [hv1]
    induction y with
    | tmul a x =>
      rw [connection_operator_tmul, hT, hv2, hleft, smul_add, TensorProduct.smul_tmul', smul_eq_mul,
        ← mul_assoc b, hbz, mul_assoc]
      rfl
    | add y y' hy hy' =>
      rw [map_add, hy, hy', ← smul_add]
      refine congrArg (b • ·) ?_
      simp only [map_add]
      abel
  · rw [Algebra.TensorProduct.basis_apply, hT, hD', mul_zero, TensorProduct.zero_tmul, zero_add]

end HodgeAtoms
