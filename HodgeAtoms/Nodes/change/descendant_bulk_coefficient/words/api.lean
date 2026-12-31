module

public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import all HodgeAtoms.Nodes.change.descendant_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
import Mathlib.Data.List.Infix

public section

namespace HodgeAtoms

/-- The normalized bulk coefficient of a monomial with a repeated odd letter vanishes. -/
theorem descendantBulkCoefficient_of_repeated {I R : Type*} [LinearOrder I] [AddCommGroup R]
    [Module ℚ R] (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → R)
    (h : ∃ i ∈ m.support, odd i = true ∧ 1 < m i) :
    descendantBulkCoefficient odd m evaluate = 0 := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  simp only [h, ite_true]

/-- The normalized bulk coefficient of a monomial without repeated odd letters is the signed sum
over the words with this monomial, divided by the factorial of the length. -/
theorem descendantBulkCoefficient_eq_sum_words {I R : Type*} [LinearOrder I] [AddCommGroup R]
    [Module ℚ R] (odd : I → Bool) (m : I →₀ ℕ) (evaluate : List I → R)
    (h : ¬ ∃ i ∈ m.support, odd i = true ∧ 1 < m i) :
    descendantBulkCoefficient odd m evaluate =
      ((m.toMultiset.toList.length.factorial : ℚ)⁻¹) •
        ∑ word ∈ m.toMultiset.toList.permutations.toFinset,
          (-1 : ℚ) ^ (m.toMultiset.toList.countP odd * (m.toMultiset.toList.countP odd - 1) / 2 +
            monomialInversionCount odd word) • evaluate word := by
  classical
  unfold descendantBulkCoefficient
  dsimp only
  simp only [h, ite_false]
  refine congrArg _ (Finset.sum_congr rfl fun word _ => ?_)
  rw [monomialInversionCount_eq_tails]
  rfl

end HodgeAtoms
