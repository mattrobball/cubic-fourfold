module

public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.countable_super_polynomial_algebra_public.monomialBidegree

public section

namespace HodgeAtoms

local notation "BulkIndex[" d "]" => (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
  Finset {a : {n : ℕ // 0 < n} // Odd (d a)})

/-- The multi-index of a bulk monomial is the even exponents plus one for each odd coordinate. -/
theorem bulkIndexExponent_eq {d : {a : ℕ // 0 < a} → ℕ} (m : BulkIndex[d]) :
    bulkIndexExponent m =
      m.1.mapDomain Subtype.val + ∑ a ∈ m.2, Finsupp.single a.val 1 := by rfl

/-- The multi-index of the empty bulk monomial is zero. -/
theorem bulkIndexExponent_zero {d : {a : ℕ // 0 < a} → ℕ} :
    bulkIndexExponent ((0, ∅) : BulkIndex[d]) = 0 := by
  rw [bulkIndexExponent_eq, Finsupp.mapDomain_zero, Finset.sum_empty, add_zero]

/-- The total degree of the multi-index of a bulk monomial is its first bidegree. -/
theorem bulkIndexExponent_sum_degree {d : {a : ℕ // 0 < a} → ℕ} (m : BulkIndex[d]) :
    ((bulkIndexExponent m).sum fun i c => (c : ℤ) * (2 - (d i : ℤ))) =
      (CountableSuperPolynomialAlgebra.monomialBidegree d m).1 := by
  classical
  have h0 : ∀ i : {a : ℕ // 0 < a}, ((0 : ℕ) : ℤ) * (2 - (d i : ℤ)) = 0 := fun i => by
    rw [Nat.cast_zero, zero_mul]
  have hadd : ∀ (i : {a : ℕ // 0 < a}) (b c : ℕ),
      ((b + c : ℕ) : ℤ) * (2 - (d i : ℤ)) = (b : ℤ) * (2 - (d i : ℤ)) + (c : ℤ) * (2 - (d i : ℤ)) :=
    fun i b c => by rw [Nat.cast_add, add_mul]
  have hodd : ∀ s : Finset {a : {n : ℕ // 0 < n} // Odd (d a)},
      ((∑ a ∈ s, Finsupp.single a.val 1 : {a : ℕ // 0 < a} →₀ ℕ).sum
        fun i c => (c : ℤ) * (2 - (d i : ℤ))) = ∑ a ∈ s, (2 - (d a.1 : ℤ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, Finsupp.sum_zero_index]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' h0 hadd, ih,
        Finsupp.sum_single_index (h0 _), Nat.cast_one, one_mul]
  rw [bulkIndexExponent_eq, Finsupp.sum_add_index' h0 hadd, hodd,
    Finsupp.sum_mapDomain_index h0 hadd]
  rfl

/-- The sign operator multiplies the degree-`k` component by `(-1)^k`. -/
theorem torusBorelSign_apply (κ Y : Type) [TopologicalSpace Y] [MulAction (κ → ℂˣ) Y]
    (x : torusBorelCohomology κ Y) (n k : ℕ) :
    ((torusBorelSign κ Y x).val n) k = (-1 : ℂ) ^ k • (x.val n) k :=
  (torusBorelSign_existsUnique κ Y).choose_spec.1 x n k

end HodgeAtoms
