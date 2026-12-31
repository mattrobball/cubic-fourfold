module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The powers of a cube root of unity with exponents in `ℤ/3`: sums become products. -/
theorem pow_val_sum {ζ : ℂ} (hζ : ζ ^ 3 = 1) {ι : Type*} (s : Finset ι) (g : ι → ZMod 3) :
    ζ ^ (∑ i ∈ s, g i).val = ∏ i ∈ s, ζ ^ (g i).val := by
  have hadd (a b : ZMod 3) : ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
    rw [ZMod.val_add, ← pow_eq_pow_mod _ hζ, pow_add]
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hadd, ih]

/-- A diagonal matrix with entries of modulus one is unitary. -/
theorem diagonal_mem_unitaryGroup {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ = 1) :
    diagonal d ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
    ← diagonal_one]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hd]
  simp

/-- A permutation matrix is unitary. -/
theorem permMatrix_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.permMatrix ℂ ∈ unitaryGroup (Fin n) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul]
  simp

/-- The change of variables of a diagonal matrix multiplies each variable by a number. -/
theorem linearChange_diagonal {n : ℕ} (d : Fin n → ℂ) (i : Fin n) :
    (∑ j, C (diagonal d i j) * X j : MvPolynomial (Fin n) ℂ) = d i • X i := by
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [diagonal_apply_ne' _ hj]; simp) (by simp),
    diagonal_apply_eq, smul_eq_C_mul]

/-- The change of variables of a permutation matrix permutes the variables. -/
theorem linearChange_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    (∑ j, C (σ.permMatrix ℂ i j) * X j : MvPolynomial (Fin n) ℂ) = X (σ i) := by
  rw [Finset.sum_eq_single (σ i) (fun j _ hj => by simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hj.symm]) (by simp)]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]

/-- A diagonal matrix of cube roots of unity keeps the Fermat cubic. -/
theorem fermatCubic_diagonal {n : ℕ} {d : Fin n → ℂ} (hd : ∀ i, d i ^ 3 = 1) :
    aeval (fun i => ∑ j, C (diagonal d i j) * X j) (∑ i, X i ^ 3 : MvPolynomial (Fin n) ℂ) =
      ∑ i, X i ^ 3 := by
  simp only [map_sum, map_pow, aeval_X, linearChange_diagonal, smul_pow, hd, one_smul]

/-- A permutation matrix keeps the Fermat cubic. -/
theorem fermatCubic_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    aeval (fun i => ∑ j, C (σ.permMatrix ℂ i j) * X j) (∑ i, X i ^ 3 : MvPolynomial (Fin n) ℂ) =
      ∑ i, X i ^ 3 := by
  simp only [map_sum, map_pow, aeval_X, linearChange_permMatrix]
  exact Equiv.sum_comp σ (fun i => (X i ^ 3 : MvPolynomial (Fin n) ℂ))

/-- A product of variables under a diagonal change of variables. -/
theorem prod_X_diagonal {n : ℕ} (d : Fin n → ℂ) (s : Finset (Fin n)) :
    aeval (fun i => ∑ j, C (diagonal d i j) * X j) (∏ i ∈ s, X i : MvPolynomial (Fin n) ℂ) =
      (∏ i ∈ s, d i) • ∏ i ∈ s, X i := by
  simp only [map_prod, aeval_X, linearChange_diagonal, smul_eq_C_mul, Finset.prod_mul_distrib]

/-- A product of variables under a permutation of the variables. -/
theorem prod_X_permMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Finset (Fin n)) :
    aeval (fun i => ∑ j, C (σ.permMatrix ℂ i j) * X j) (∏ i ∈ s, X i : MvPolynomial (Fin n) ℂ) =
      ∏ i ∈ s.map σ.toEmbedding, X i := by
  simp only [map_prod, aeval_X, linearChange_permMatrix, Finset.prod_map, Equiv.coe_toEmbedding]

/-- Two subsets with the same number of elements are exchanged by a permutation. -/
theorem exists_perm_map_eq {n : ℕ} {s t : Finset (Fin n)} (h : s.card = t.card) :
    ∃ σ : Equiv.Perm (Fin n), s.map σ.toEmbedding = t := by
  obtain ⟨e⟩ : Nonempty (s ≃ t) := ⟨Finset.equivOfCardEq h⟩
  refine ⟨e.extendSubtype, ?_⟩
  refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) (by simp [h])
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hi
  exact e.extendSubtype_mem j hj

end HodgeAtoms
