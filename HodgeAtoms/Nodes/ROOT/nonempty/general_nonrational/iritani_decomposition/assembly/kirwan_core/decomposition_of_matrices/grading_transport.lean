module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.string_divisor_statement.has_bulk_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.IsActualConeBulkStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.blowupTargetCompletion

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.grading_of_coefficients

public section

open CategoryTheory
open scoped DirectSum TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

/-- The coefficients that decide the degree of an element may be read in an equal package. -/
theorem mem_iSup_grading_of_equal_package {Λ : Type} [AddCommGroup Λ] (r : ℤ)
    {d : {a : ℕ // 0 < a} → ℕ} :
    let laur := blowupLaurent ℂ r
    letI := laur.commRing
    letI := laur.algebra
    ∀ (tc tc' : Σ (QW : AddSubmonoid Λ) (degQ : QW →+ ℤ) (eQ : QW →+ ℝ),
        ConeBulkCompletionData ℂ laur.carrier laur.grading QW degQ eQ d) (_ : tc = tc')
      (A : AlgCat.{0} ℂ) (h : A = coneBulkCompletedAlgebra tc.2.2.2)
      (h' : A = coneBulkCompletedAlgebra tc'.2.2.2)
      (grading : ℤ × ZMod 2 → Submodule ℂ A) [GradedRing grading]
      (𝒜 : ZMod 2 → Submodule ℂ A) (F : ℕ → Ideal A)
      (_ : IsActualConeBulkStructure tc.2.2.2 (eqToIso h).toAlgEquiv grading 𝒜 F)
      (w : ℤ) (x : A) (y : coneBulkCompletedAlgebra tc'.2.2.2)
      (_ : (eqToIso h').toAlgEquiv x = y)
      (_ : ∀ (β : tc'.1) (ν : ({n : {n : ℕ // 0 < n} // Even (d n)} →₀ ℕ) ×
          Finset {n : {n : ℕ // 0 < n} // Odd (d n)}) (m : ℕ) (k : ℤ),
        laur.presentation.coefficient m k (coneBulkCoefficient tc'.2.2.2 β ν y) ≠ 0 →
        tc'.2.1 β + k * (if Even r then -2 else -1) +
          (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
            ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (m : ℤ) = w),
      x ∈ ⨆ p : ZMod 2, grading (w, p) := by
  intro laur tc tc' H A h h' grading _ 𝒜 F hs w x y hy hx
  subst H
  subst hy
  exact mem_iSup_grading_of_coefficients r _ h grading 𝒜 F hs w x hx

end HodgeAtoms
