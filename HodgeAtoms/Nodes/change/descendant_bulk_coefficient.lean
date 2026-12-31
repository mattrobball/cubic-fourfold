module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finsupp.Multiset
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.Module.Rat

@[expose] public noncomputable section

namespace HodgeAtoms

/-- Extract a monomial in even and odd formal bulk coordinates from a sum over ordered
insertions. A coordinate has the parity of its class, so the full bulk insertion is even.
Move the coordinates to the left, then put them in increasing order. -/
@[blueprint "descendant_bulk_coefficient"]
def descendantBulkCoefficient {I R : Type*} [LinearOrder I]
    [AddCommGroup R] [Module ℚ R] (odd : I → Bool)
    (m : I →₀ ℕ) (evaluate : List I → R) : R := by
  classical
  let letters := m.toMultiset.toList
  let oddCount := letters.countP odd
  exact if ∃ i ∈ m.support, odd i = true ∧ 1 < m i then 0 else
    ((letters.length.factorial : ℚ)⁻¹) •
      ∑ word ∈ letters.permutations.toFinset,
        let inversions := (word.tails.map fun tail =>
          match tail with
          | [] => 0
          | i :: rest => if odd i then rest.countP (fun j => odd j && decide (j < i)) else 0).sum
        (-1 : ℚ) ^ (oddCount * (oddCount - 1) / 2 + inversions) • evaluate word

end HodgeAtoms
