module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

public section

open scoped BigOperators

namespace HodgeAtoms

/-- The coefficient of a signed expansion in a reindexed basis is the signed coordinate. -/
@[blueprint "HodgeAtoms.signed_coeff_eq_repr"]
theorem signed_coeff_eq_repr {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] {N : ℕ}
    (e : J ≃ Fin N) (b : Module.Basis (Fin N) ℂ V) (φ : J → V) (hφ : ∀ i, b (e i) = φ i)
    (rpr : J → V → ℂ) (hrpr : ∀ i y, b.repr y (e i) = rpr i y)
    (s c : J → ℂ) (hs : ∀ i, s i * s i = 1) (y : V) (hy : y = ∑ i, (s i * c i) • φ i) (i : J) :
    c i = s i * rpr i y := by
  classical
  have h1 : b.repr y (e i) = s i * c i := by
    rw [hy, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [map_smul, Finsupp.smul_apply, ← hφ, Module.Basis.repr_self, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro i' _ hi'
      rw [map_smul, Finsupp.smul_apply, ← hφ, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne (fun h => hi' (e.injective h.symm)), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hrpr, h1, ← mul_assoc, hs, one_mul]

/-- Reconstruction of a vector from its signed coordinates in a reindexed basis. -/
@[blueprint "HodgeAtoms.sum_signed_repr"]
theorem sum_signed_repr {V J : Type} [AddCommGroup V] [Module ℂ V] [Fintype J] {N : ℕ}
    (e : J ≃ Fin N) (b : Module.Basis (Fin N) ℂ V) (φ : J → V) (hφ : ∀ i, b (e i) = φ i)
    (rpr : J → V → ℂ) (hrpr : ∀ i y, b.repr y (e i) = rpr i y)
    (s c : J → ℂ) (hs : ∀ i, s i * s i = 1) (y : V) (hc : ∀ i, c i = s i * rpr i y) :
    y = ∑ i, (s i * c i) • φ i := by
  have h1 : ∑ i, (s i * c i) • φ i = ∑ o, b.repr y o • b o :=
    Fintype.sum_equiv e _ _ fun i => by rw [hc, ← mul_assoc, hs, one_mul, hrpr, hφ]
  rw [h1, b.sum_repr]

/-- The row of a derivative plus a matrix product, read through a reindexing of the rows. -/
@[blueprint "HodgeAtoms.matrix_row_reindex"]
theorem matrix_row_reindex {R J K : Type} [NonUnitalNonAssocSemiring R] [Fintype J] {N : ℕ}
    (e : J ≃ Fin N) (q : J → ℕ) (der : ℕ → R → R) (M : Matrix (Fin N) (Fin N) R)
    (Φ : J → K → R) (i : J) (j : K) :
    ((Matrix.of fun o j' => der (q (e.symm o)) (Φ (e.symm o) j')) +
        M * Matrix.of fun o j' => Φ (e.symm o) j') (e i) j =
      der (q i) (Φ i j) + ∑ i', M (e i) (e i') * Φ i' j := by
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, e.symm_apply_apply]
  congr 1
  exact (Fintype.sum_equiv e _ _ fun i' => by rw [Matrix.of_apply, e.symm_apply_apply]).symm

end HodgeAtoms
