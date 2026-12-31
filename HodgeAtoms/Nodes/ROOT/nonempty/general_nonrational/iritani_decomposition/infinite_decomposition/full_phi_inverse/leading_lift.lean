module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.lambda_phase
public import Mathlib.LinearAlgebra.StdBasis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.leading_block
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

set_option autoImplicit false

/-- An endomorphism of a finite free module whose matrix is the image of an invertible complex
matrix is invertible. -/
theorem isUnit_end_of_complex_matrix {A : Type*} [Ring A] (τ : ℂ →+* A) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (J : Matrix κ κ ℂ) (hJ : IsUnit J) (L : Module.End A (κ → A))
    (hL : ∀ i j, L (Pi.basisFun A κ j) i = τ (J i j)) : IsUnit L := by
  obtain ⟨N, hJN, hNJ⟩ := isUnit_iff_exists.1 hJ
  have hLJ : L = matrixEndExtend τ (Matrix.toLin' J) := by
    refine (Pi.basisFun A κ).ext fun j => funext fun i => ?_
    rw [matrixEndExtend_basis_apply, hL, Pi.basisFun_apply, Matrix.toLin'_apply,
      Matrix.mulVec_single_one]
    rfl
  refine isUnit_iff_exists.2 ⟨matrixEndExtend τ (Matrix.toLin' N), ?_, ?_⟩
  · rw [hLJ, ← matrixEndExtend_mul, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hJN,
      Matrix.toLin'_one]
    exact matrixEndExtend_one τ
  · rw [hLJ, ← matrixEndExtend_mul, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hNJ,
      Matrix.toLin'_one]
    exact matrixEndExtend_one τ

/-- The leading matrix of the base and center columns, the identity on the base block, zero to its
right, and the Fourier matrix `ζ ^ (-j (l + 1))` on the center block, is invertible. -/
theorem leading_end_isUnit (r : ℕ) (hr : 2 ≤ r) {A : Type*} [Ring A] (τ : ℂ →+* A)
    {IX IZ : Type*} [Fintype IX] [Fintype IZ] [DecidableEq IX] [DecidableEq IZ]
    [Fintype (IX ⊕ (Fin (r - 1) × IZ))] [DecidableEq (IX ⊕ (Fin (r - 1) × IZ))]
    (D : IZ → IX → ℂ) (L : Module.End A (IX ⊕ (Fin (r - 1) × IZ) → A))
    (hXX : ∀ x y, L (Pi.basisFun A _ (.inl y)) (.inl x) = if x = y then 1 else 0)
    (hXZ : ∀ x m, L (Pi.basisFun A _ (.inr m)) (.inl x) = 0)
    (hZX : ∀ j z x, L (Pi.basisFun A _ (.inl x)) (.inr (j, z)) = τ (D z x))
    (hZZ : ∀ j z l m, L (Pi.basisFun A _ (.inr (l, m))) (.inr (j, z)) =
      if z = m then
        τ ((Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ (j.val * (l.val + 1)))⁻¹)
      else 0) : IsUnit L := by
  classical
  have hcast : ((r - 1 : ℕ) : ℂ) = (r : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hF := (lambdaPhase_block_isUnit r hr).2.1
  rw [hcast] at hF
  let J : Matrix (IX ⊕ (Fin (r - 1) × IZ)) (IX ⊕ (Fin (r - 1) × IZ)) ℂ := fun i j =>
    match i, j with
    | .inl x, .inl y => if x = y then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (_, z), .inl x => D z x
    | .inr (j, z), .inr (l, m) => if z = m then
        (Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ (j.val * (l.val + 1)))⁻¹ else 0
  have hJ : IsUnit J := isUnit_of_block_copies _ hF (Equiv.refl _) J
    (fun i => ite_eq_left rfl) (fun i j hij => ite_eq_right hij) (fun _ _ => rfl)
    (fun j l z => ite_eq_left rfl) (fun j l z w hzw => ite_eq_right hzw)
  refine isUnit_end_of_complex_matrix τ J hJ L fun i j => ?_
  rcases i with x | ⟨j', z⟩ <;> rcases j with y | ⟨l, m⟩
  · rw [hXX]
    change _ = τ (if x = y then 1 else 0)
    split_ifs
    · rw [map_one]
    · rw [map_zero]
  · rw [hXZ]
    exact (map_zero τ).symm
  · exact hZX j' z y
  · rw [hZZ]
    change _ = τ (if z = m then _ else 0)
    split_ifs
    · rfl
    · rw [map_zero]

/-- The leading value of a center column times its scale is an entry of the Fourier matrix. -/
theorem lambdaPhase_mul_scale (r : ℕ) (hr : 2 ≤ r) (j l : ℕ) :
    (-1 : ℂ) ^ l * lambdaPhase r j ^ (l + 1) *
        ((-1) ^ l * Complex.exp (Real.pi * Complex.I * r * (l + 1) / ((r : ℂ) - 1))) =
      (Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ (j * (l + 1)))⁻¹ := by
  have hr1 : (r : ℂ) - 1 ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast (show r ≠ 1 by omega)
  have hlam : lambdaPhase r j = (Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ j)⁻¹ *
      Complex.exp (-(Real.pi * r / ((r : ℂ) - 1)) * Complex.I) := by
    show Complex.exp _ = (Complex.exp _ ^ j)⁻¹ * Complex.exp _
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have hsign : (-1 : ℂ) ^ l * (-1) ^ l = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  have hc : Complex.exp (-(Real.pi * r / ((r : ℂ) - 1)) * Complex.I) ^ (l + 1) *
      Complex.exp (Real.pi * Complex.I * r * (l + 1) / ((r : ℂ) - 1)) = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    refine (congrArg Complex.exp ?_).trans Complex.exp_zero
    push_cast
    field_simp
    ring
  rw [hlam, mul_pow, inv_pow, ← pow_mul]
  linear_combination ((Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ (j * (l + 1)))⁻¹ *
      (Complex.exp (-(Real.pi * r / ((r : ℂ) - 1)) * Complex.I) ^ (l + 1) *
        Complex.exp (Real.pi * Complex.I * r * (l + 1) / ((r : ℂ) - 1)))) * hsign +
    (Complex.exp (2 * Real.pi * Complex.I / ((r : ℂ) - 1)) ^ (j * (l + 1)))⁻¹ * hc

end HodgeAtoms
