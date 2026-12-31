module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

public section

namespace HodgeAtoms

/-- A matrix whose entries are given by a nilpotent matrix of sums is nilpotent. -/
theorem isNilpotent_of_entries {n : ℕ} {L' : Type*} [CommRing L'] [Algebra ℂ L']
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (v : Fin (n + 1) → L')
    (hN : IsNilpotent (Matrix.of fun k l : Fin (n + 1) =>
      ∑ i, v i * algebraMap ℂ L' (a i l k)))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L')
    (hM : ∀ l k, M k l = ∑ i, v i * algebraMap ℂ L' (a i l k)) : IsNilpotent M := by
  have h : M = Matrix.of fun k l : Fin (n + 1) => ∑ i, v i * algebraMap ℂ L' (a i l k) :=
    Matrix.ext fun k l => hM l k
  rw [h]
  exact hN

/-- If the entries of `M` are `∑ i, v i * a i l k` and the row `i = 0` of `a` is the identity,
then subtracting the scalar `c` from `M` amounts to subtracting `c` from `v 0`. -/
theorem isNilpotent_sub_smul_one_of_entries {n : ℕ} {L' : Type*} [CommRing L'] [Algebra ℂ L']
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ)
    (ha : ∀ l k, a 0 l k = if l = k then 1 else 0) (v : Fin (n + 1) → L') (c : L')
    (hN : IsNilpotent (Matrix.of fun k l : Fin (n + 1) =>
      ∑ i, (v i - if i = 0 then c else 0) * algebraMap ℂ L' (a i l k)))
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) L')
    (hM : ∀ l k, M k l = ∑ i, v i * algebraMap ℂ L' (a i l k)) :
    IsNilpotent (M - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L')) := by
  have h : M - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L') =
      Matrix.of fun k l : Fin (n + 1) =>
        ∑ i, (v i - if i = 0 then c else 0) * algebraMap ℂ L' (a i l k) := by
    ext k l
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, hM, Matrix.of_apply, sub_mul,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ha,
      smul_eq_mul]
    by_cases hkl : l = k
    · subst hkl; simp
    · simp [hkl, Ne.symm hkl]
  rw [h]
  exact hN

/-- The form of `isNilpotent_of_entries` for a matrix given by its entry function. -/
theorem isNilpotent_of_entry_function {n : ℕ} {L' : Type*} [CommRing L'] [Algebra ℂ L']
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ) (v : Fin (n + 1) → L')
    (hN : IsNilpotent (Matrix.of fun k l : Fin (n + 1) =>
      ∑ i, v i * algebraMap ℂ L' (a i l k)))
    (f : Fin (n + 1) → Fin (n + 1) → L')
    (hf : ∀ l k, f k l = ∑ i, v i * algebraMap ℂ L' (a i l k)) : IsNilpotent (Matrix.of f) :=
  isNilpotent_of_entries a v hN _ hf

/-- The form of `isNilpotent_sub_smul_one_of_entries` for a matrix given by its entry function. -/
theorem isNilpotent_sub_smul_one_of_entry_function {n : ℕ} {L' : Type*} [CommRing L'] [Algebra ℂ L']
    (a : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℂ)
    (ha : ∀ l k, a 0 l k = if l = k then 1 else 0) (v : Fin (n + 1) → L') (c : L')
    (hN : IsNilpotent (Matrix.of fun k l : Fin (n + 1) =>
      ∑ i, (v i - if i = 0 then c else 0) * algebraMap ℂ L' (a i l k)))
    (f : Fin (n + 1) → Fin (n + 1) → L')
    (hf : ∀ l k, f k l = ∑ i, v i * algebraMap ℂ L' (a i l k)) :
    IsNilpotent (Matrix.of f - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L')) :=
  isNilpotent_sub_smul_one_of_entries a ha v c hN _ hf

/-- A matrix is nilpotent if the matrix with the same entry function is. -/
theorem isNilpotent_of_matrixOf {n : ℕ} {L' : Type*} [CommRing L']
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) L'}
    (h : IsNilpotent (Matrix.of fun k l => M k l)) : IsNilpotent M := h

/-- The form of `isNilpotent_of_matrixOf` for a matrix minus a scalar. -/
theorem isNilpotent_sub_smul_one_of_matrixOf {n : ℕ} {L' : Type*} [CommRing L']
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) L'} {c : L'}
    (h : IsNilpotent ((Matrix.of fun k l => M k l) -
      c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L'))) :
    IsNilpotent (M - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) L')) := h

end HodgeAtoms
