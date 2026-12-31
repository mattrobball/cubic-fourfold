module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.restricted_pairing_signs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.laurent_ext

public section

open CategoryTheory
open scoped TensorProduct Classical

namespace HodgeAtoms

open BlowupCoefficientRings

/-- If every nonzero coefficient of `x` at a bulk monomial with `mb.2.card` odd factors has
`mb.2.card + i = m` modulo 2, then the parity sign map sends `x` to `(-1)^(m + i) x`. -/
theorem coneBulk_parity_eq_smul_of_coeff
    {du : ℤ} (laur : LaurentGradedCompletionData ℂ 2 du)
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ}
    {d : {a : ℕ // 0 < a} → ℕ}
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1 laur.2.2.1 laur.2.2.2.1
      M inferInstance degM wt d) :
    letI : CommRing laur.1 := laur.2.1
    letI : Algebra ℂ laur.1 := laur.2.2.1
    ∀ (P : coneBulkCompletedAlgebra data →ₗ[ℂ] coneBulkCompletedAlgebra data),
      (∀ (x : coneBulkCompletedAlgebra data) (c : M)
        (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
          Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
        LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb (P x)) =
        (-1 : ℂ) ^ mb.2.card * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
          (coneBulkCoefficient data c mb x)) →
      ∀ (x : coneBulkCompletedAlgebra data) (m i : ℕ),
        (∀ (c : M)
          (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
            Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
          LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
            (coneBulkCoefficient data c mb x) ≠ 0 →
          (mb.2.card : ZMod 2) + (i : ZMod 2) = (m : ZMod 2)) →
        P x = ((-1 : ℂ) ^ (m + i)) • x := by
  letI : CommRing laur.1 := laur.2.1
  letI : Algebra ℂ laur.1 := laur.2.2.1
  classical
  intro P hP x m i hcond
  have hpow_mod : ∀ {a b : ℕ}, (a : ZMod 2) = (b : ZMod 2) →
      (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
    intro a b h
    have hsign_mod : ∀ n : ℕ, (-1 : ℂ) ^ n = (-1 : ℂ) ^ ((n : ZMod 2).val) := by
      intro n
      rw [neg_one_pow_eq_pow_mod_two n, ZMod.val_natCast]
    calc (-1 : ℂ) ^ a = (-1 : ℂ) ^ ((a : ZMod 2).val) := hsign_mod a
      _ = (-1 : ℂ) ^ ((b : ZMod 2).val) := by rw [h]
      _ = (-1 : ℂ) ^ b := (hsign_mod b).symm
  have hpow_zmod_eq : ∀ (n m i : ℕ),
      ((n : ZMod 2) + (i : ZMod 2) = (m : ZMod 2)) →
      (n : ZMod 2) = ((m + i : ℕ) : ZMod 2) := by
    intro n m i h
    have hxx : ∀ z : ZMod 2, z + z = 0 := by
      intro z
      fin_cases z <;> decide
    have hadd := congrArg (fun t : ZMod 2 => t + (i : ZMod 2)) h
    have hleft : ((n : ZMod 2) + (i : ZMod 2)) + (i : ZMod 2) = (n : ZMod 2) := by
      rw [add_assoc, hxx, add_zero]
    have hright : (m : ZMod 2) + (i : ZMod 2) = ((m + i : ℕ) : ZMod 2) := by
      push_cast
      rfl
    rw [hleft, hright] at hadd
    exact hadd
  have hmul_coeff : ∀ (c : ℂ) (y : coneBulkCompletedAlgebra data) (cM : M)
      (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
        Finset {a : {n : ℕ // 0 < n} // Odd (d a)}) (p : ℕ) (n : ℤ),
      LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient data cM mb (c • y)) =
      c * LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
        (coneBulkCoefficient data cM mb y) := by
    intro c y cM mb p n
    rw [map_smul, map_smul]
    simp [smul_eq_mul]
  apply coneBulk_eq_of_laurentCoefficient laur data (P x) (((-1 : ℂ) ^ (m + i)) • x)
  intro c mb p n
  have hp := hP x c mb p n
  have hsm := hmul_coeff ((-1 : ℂ) ^ (m + i)) x c mb p n
  rw [hp, hsm]
  by_cases hzero : LaurentCompletionPresentation.coefficient laur.2.2.2.2 p n
      (coneBulkCoefficient data c mb x) = 0
  · rw [hzero, mul_zero, mul_zero]
  · have hmod := hcond c mb p n hzero
    have hpow := hpow_mod (hpow_zmod_eq (mb.2.card) m i hmod)
    rw [hpow]

end HodgeAtoms
