module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants.initial_scalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers_scalar_coeff
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.frame_approximation.reindex_support
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public section

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

/-- The native unit coefficient at exponent -1 cancels the initial Fourier shift
after reindexing by the ramification stride. -/
theorem iritaniInitialScalarCancellation (r j : ℕ) (hr : 2 ≤ r)
    (L : LaurentGradedCompletionData ℂ 2 (if Even (r : ℤ) then -2 else -1))
    (m : ℕ) (k : ℤ) :
    let s : ℤ := ramificationIndex (r : ℤ) (Int.ofNat_le.mpr hr)
    let t := s / ((r - 1 : ℕ) : ℤ)
    (if m = 0 ∧ t ∣ k then
       if k / t = -1 then -(((r - 1 : ℕ) : ℂ)) * lambdaPhase r j else 0
     else 0) + ((r : ℂ) - 1) • L.2.2.2.2.1.2.2 m k (fourierInitialScalars r j hr L).1 = 0 := by
  intro s t
  have ht : t = s / ((r : ℤ) - 1) := by
    unfold t
    rw [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]
  have hne : t ≠ 0 := by
    rw [ht]
    exact (frameApprox_stride_eq (Int.ofNat_le.mpr hr)).2.1
  have hc : L.2.2.2.2.1.2.2 m k (fourierInitialScalars r j hr L).1 =
      if -t = k then (if m = 0 then lambdaPhase r j else 0) else 0 := by
    letI := L.commRing
    letI := L.algebra
    let p := L.presentation
    rw [fourierInitialScalars_def, ht]
    change p.coefficient m k (p.polynomialMap
      (algebraMap ℂ _ (lambdaPhase r j) * LaurentPolynomial.T (-(s / ((r : ℤ) - 1))))) = _
    rw [coefficient_polynomialMap (by split <;> norm_num), LaurentPolynomial.algebraMap_apply,
      Polynomial.algebraMap_apply, LaurentPolynomial.coeff_C_mul_T]
    split <;> simp [Polynomial.coeff_C]
  rw [hc]
  by_cases hm : m = 0
  · by_cases hk : -t = k
    · have hkt : k = t * (-1) := by rw [← hk, mul_neg_one]
      have hdiv : k / t = -1 := by rw [hkt, Int.mul_ediv_cancel_left _ hne]
      rw [ite_eq_left ⟨hm, ⟨-1, hkt⟩⟩, ite_eq_left hdiv, ite_eq_left hk, ite_eq_left hm,
        Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one, smul_eq_mul, neg_mul, neg_add_cancel]
    · rw [ite_eq_right hk, smul_zero, add_zero]
      split
      · next h =>
          apply ite_eq_right
          intro he
          have hmul := Int.mul_ediv_cancel' h.2
          rw [he, mul_neg_one] at hmul
          exact hk hmul
      · rfl
  · simp [hm]

end HodgeAtoms
